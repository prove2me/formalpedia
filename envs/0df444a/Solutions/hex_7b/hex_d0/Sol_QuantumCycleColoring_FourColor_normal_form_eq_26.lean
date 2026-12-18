-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.normal_form_eq_26
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:41:52.176668+00:00
-- url     : https://prove2.me/submissions/30900b6a-5eca-43d4-a6c4-420102a0a6c2

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Definitions.hex_f3.hex_38.Def_QuantumCycleColoring_FourColor_CycleAlgorithm

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped Kronecker ComplexOrder

open QuantumCycleColoring.FourColor
open Matrix Filter Topology

namespace QuantumCycleColoring.FourColor.NF

/-- A singular value decomposition `X = U Σ Vᵀ` with isometries `U`, `V` and positive singular
values, indexed by `Fin N`. -/
lemma svd_fact {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    (X : Matrix K S ℂ) :
    ∃ (N : ℕ) (σ : Fin N → ℝ) (U : Matrix K (Fin N) ℂ) (V : Matrix S (Fin N) ℂ),
      (∀ i, 0 ≤ σ i) ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      (∀ k s, X k s = ∑ i, U k i * (σ i : ℂ) * V s i) ∧
      ∑ i, σ i ^ 2 = ∑ k, ∑ s, ‖X k s‖ ^ 2 := by
  set H : Matrix S S ℂ := Xᴴ * X with hHdef
  have hH : H.IsHermitian := isHermitian_conjTranspose_mul_self X
  have hHpsd : H.PosSemidef := posSemidef_conjTranspose_mul_self X
  set W : Matrix S S ℂ := (hH.eigenvectorUnitary : Matrix S S ℂ) with hWdef
  have hW1 : star W * W = 1 := Unitary.coe_star_mul_self _
  have hW2 : W * star W = 1 := Unitary.coe_mul_star_self _
  set lam : S → ℝ := hH.eigenvalues with hlam
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => hHpsd.eigenvalues_nonneg j
  set col : S → S → ℂ := fun j s => W s j with hcol
  have heig : ∀ j, H *ᵥ col j = (lam j : ℂ) • col j := by
    intro j
    have := hH.mulVec_eigenvectorBasis j
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)] at this
    exact this
  -- Gram matrix of the vectors `X col_j`
  have hgram : ∀ j j', ∑ k, star ((X *ᵥ col j) k) * (X *ᵥ col j') k =
      (lam j' : ℂ) * (star W * W) j j' := by
    intro j j'
    have h1 : ∑ k, star ((X *ᵥ col j) k) * (X *ᵥ col j') k =
        star (col j) ⬝ᵥ (H *ᵥ col j') := by
      rw [hHdef, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
      rfl
    rw [h1, heig, dotProduct_smul]
    simp only [smul_eq_mul, Complex.real_smul]
    congr 1
  have hzero : ∀ j, lam j = 0 → X *ᵥ col j = 0 := by
    intro j hj
    rw [← conjTranspose_mul_self_mulVec_eq_zero]
    rw [← hHdef, heig, hj]
    simp
  -- the support of the spectrum
  set S' := {j : S // lam j ≠ 0}
  set N := Fintype.card S'
  set e : Fin N ≃ S' := (Fintype.equivFin S').symm
  set σ : Fin N → ℝ := fun i => Real.sqrt (lam (e i).1)
  have hσpos : ∀ i, 0 < σ i := fun i =>
    Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam0 _) (Ne.symm (e i).2))
  have hσsq : ∀ i, σ i ^ 2 = lam (e i).1 := fun i => Real.sq_sqrt (hlam0 _)
  set U : Matrix K (Fin N) ℂ := Matrix.of fun k i => (X *ᵥ col (e i).1) k / (σ i : ℂ) with hU
  set V : Matrix S (Fin N) ℂ := Matrix.of fun s i => star (W s (e i).1) with hV
  refine ⟨N, σ, U, V, fun i => (hσpos i).le, ?_, ?_, ?_, ?_⟩
  · -- `U` is an isometry
    ext i i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hU, Matrix.of_apply]
    have hs : (σ i : ℂ) ≠ 0 := by exact_mod_cast (hσpos i).ne'
    have hs' : (σ i' : ℂ) ≠ 0 := by exact_mod_cast (hσpos i').ne'
    have h1 : ∑ k, star ((X *ᵥ col (e i).1) k / (σ i : ℂ)) * ((X *ᵥ col (e i').1) k / (σ i' : ℂ)) =
        (∑ k, star ((X *ᵥ col (e i).1) k) * (X *ᵥ col (e i').1) k) / ((σ i : ℂ) * (σ i' : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      field_simp
    rw [h1, hgram, hW1]
    by_cases hii : i = i'
    · subst hii
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one]
      have : ((σ i : ℂ) * (σ i : ℂ)) = (lam (e i).1 : ℂ) := by
        rw [← hσsq i]; push_cast; ring
      rw [this, div_self]
      exact_mod_cast (e i).2
    · have hne : (e i).1 ≠ (e i').1 := fun h => hii (e.injective (Subtype.ext h))
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hii, mul_zero, zero_div]
  · -- `V` is an isometry
    ext i i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hV, Matrix.of_apply, star_star]
    have h1 : ∑ s, W s (e i).1 * star (W s (e i').1) = (star W * W) (e i').1 (e i).1 := by
      simp only [Matrix.mul_apply, Matrix.star_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [h1, hW1]
    by_cases hii : i = i'
    · subst hii; simp
    · have hne : (e i').1 ≠ (e i).1 := fun h => hii (e.injective (Subtype.ext h.symm))
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hii]
  · -- the factorization
    intro k s
    have h1 : ∀ i, U k i * (σ i : ℂ) * V s i = (X *ᵥ col (e i).1) k * star (W s (e i).1) := by
      intro i
      have hs : (σ i : ℂ) ≠ 0 := by exact_mod_cast (hσpos i).ne'
      simp only [hU, hV, Matrix.of_apply]
      field_simp
    simp only [h1]
    rw [show (∑ i : Fin N, (X *ᵥ col (e i).1) k * star (W s (e i).1)) =
        ∑ j : S', (X *ᵥ col j.1) k * star (W s j.1) from
      Equiv.sum_comp e (fun j : S' => (X *ᵥ col j.1) k * star (W s j.1))]
    have h2 : ∑ j : S', (X *ᵥ col j.1) k * star (W s j.1) =
        ∑ j : S, (X *ᵥ col j) k * star (W s j) := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun j => lam j ≠ 0))
        (fun j => by simp) (fun j => (X *ᵥ col j) k * star (W s j))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · push Not at hj
        rw [hzero j hj]
        simp
    rw [h2]
    have h3 : ∑ j : S, (X *ᵥ col j) k * star (W s j) = (X * (W * star W)) k s := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.star_apply, hcol,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h3, hW2, Matrix.mul_one]
  · -- the norm identity
    have h1 : ∑ i, σ i ^ 2 = ∑ j : S', lam j.1 := by
      simp only [hσsq]
      exact Equiv.sum_comp e (fun j : S' => lam j.1)
    have h2 : ∑ j : S', lam j.1 = ∑ j : S, lam j := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun j => lam j ≠ 0))
        (fun j => by simp) (fun j => lam j)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · push Not at hj; rw [hj]
    have h3 : ((∑ j : S, lam j : ℝ) : ℂ) = H.trace := by
      rw [hH.trace_eq_sum_eigenvalues]
      push_cast
      rfl
    have h4 : H.trace = ((∑ k, ∑ s, ‖X k s‖ ^ 2 : ℝ) : ℂ) := by
      rw [hHdef, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h1, h2]
    exact_mod_cast h3.trans h4


/-! ### The cycle law under a local change of registers -/

section Core

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {M N q : ℕ}

/-- The register-changed POVM element: `P'_c((q,p),(q̃,p̃)) = Σ conj(V_{β q} U_{(α,m) p})
P_c((β,α),(β̃,α̃)) V_{β̃ q̃} U_{(α̃,m) p̃}`. -/
noncomputable def Pnew (P : Fin q → Matrix (b × a) (b × a) ℂ) (U : Matrix (a × Fin M) (Fin N) ℂ)
    (V : Matrix b (Fin N) ℂ) (c : Fin q) (r s : Fin N × Fin N) : ℂ :=
  ∑ t : b × a × Fin M × b × a, star (V t.1 r.1) * star (U (t.2.1, t.2.2.1) r.2) *
    P c (t.1, t.2.1) (t.2.2.2.1, t.2.2.2.2) * V t.2.2.2.1 s.1 * U (t.2.2.2.2, t.2.2.1) s.2

/-- The diagonal normal-form amplitude `Ψ(p, q) = [p = q] σ_p`. -/
noncomputable def PsiD (σ : Fin N → ℝ) (z : Fin N × Fin N) : ℂ :=
  if z.1 = z.2 then (σ z.1 : ℂ) else 0

lemma node_sum (U : Matrix (a × Fin M) (Fin N) ℂ) (V : Matrix b (Fin N) ℂ) (σ : Fin N → ℝ)
    (v : Fin M → a × b → ℂ) (hfact : ∀ α m β, v m (α, β) = ∑ i, U (α, m) i * (σ i : ℂ) * V β i)
    (α : a) (m : Fin M) (β : b) :
    ∑ z : Fin N × Fin N, V β z.2 * U (α, m) z.1 * PsiD σ z = v m (α, β) := by
  rw [hfact, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PsiD]
  rw [Finset.sum_eq_single i]
  · simp only [if_true]; ring
  · intro j _ hj; rw [if_neg (Ne.symm hj)]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

lemma core (n : ℕ) [NeZero n] (c : ZMod n → Fin q) (P : Fin q → Matrix (b × a) (b × a) ℂ)
    (v : Fin M → a × b → ℂ) (U : Matrix (a × Fin M) (Fin N) ℂ) (V : Matrix b (Fin N) ℂ)
    (σ : Fin N → ℝ) (hfact : ∀ α m β, v m (α, β) = ∑ i, U (α, m) i * (σ i : ℂ) * V β i) :
    (∑ x : ZMod n → Fin N × Fin N, ∑ y : ZMod n → Fin N × Fin N,
      (∏ ℓ : ZMod n, Pnew P U V (c ℓ) ((x (ℓ - 1)).2, (x ℓ).1) ((y (ℓ - 1)).2, (y ℓ).1)) *
        ∏ ℓ : ZMod n, (PsiD σ (y ℓ) * star (PsiD σ (x ℓ)))) =
    ∑ x : ZMod n → a × b, ∑ y : ZMod n → a × b,
      (∏ ℓ : ZMod n, P (c ℓ) ((x (ℓ - 1)).2, (x ℓ).1) ((y (ℓ - 1)).2, (y ℓ).1)) *
        ∏ ℓ : ZMod n, (∑ m, v m (y ℓ) * star (v m (x ℓ))) := by
  -- the summand of the left side for a fixed choice `τ` of indices at every node
  set T := b × a × Fin M × b × a
  set g : T → ZMod n → (ZMod n → Fin N × Fin N) → (ZMod n → Fin N × Fin N) → ℂ :=
    fun t ℓ x y => star (V t.1 (x (ℓ - 1)).2) * star (U (t.2.1, t.2.2.1) (x ℓ).1) *
      P (c ℓ) (t.1, t.2.1) (t.2.2.2.1, t.2.2.2.2) * V t.2.2.2.1 (y (ℓ - 1)).2 *
      U (t.2.2.2.2, t.2.2.1) (y ℓ).1 with hg
  have hP : ∀ x y : ZMod n → Fin N × Fin N,
      (∏ ℓ : ZMod n, Pnew P U V (c ℓ) ((x (ℓ - 1)).2, (x ℓ).1) ((y (ℓ - 1)).2, (y ℓ).1)) =
        ∑ τ : ZMod n → T, ∏ ℓ, g (τ ℓ) ℓ x y := by
    intro x y
    simp only [Pnew]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  -- for a fixed `τ`, the sums over `x` and `y` factor node by node
  have hτ : ∀ τ : ZMod n → T, (∑ x : ZMod n → Fin N × Fin N, ∑ y : ZMod n → Fin N × Fin N,
      (∏ ℓ, g (τ ℓ) ℓ x y) * ∏ ℓ : ZMod n, (PsiD σ (y ℓ) * star (PsiD σ (x ℓ)))) =
      (∏ ℓ, P (c ℓ) ((τ ℓ).1, (τ ℓ).2.1) ((τ ℓ).2.2.2.1, (τ ℓ).2.2.2.2)) *
        (∏ ℓ, star (v (τ ℓ).2.2.1 ((τ ℓ).2.1, (τ (ℓ + 1)).1))) *
        ∏ ℓ, v (τ ℓ).2.2.1 ((τ ℓ).2.2.2.2, (τ (ℓ + 1)).2.2.2.1) := by
    intro τ
    set A : (ZMod n → Fin N × Fin N) → ℂ := fun x => ∏ ℓ, (star (V (τ (ℓ + 1)).1 (x ℓ).2) *
      star (U ((τ ℓ).2.1, (τ ℓ).2.2.1) (x ℓ).1) * star (PsiD σ (x ℓ))) with hA
    set B : (ZMod n → Fin N × Fin N) → ℂ := fun y => ∏ ℓ, (V (τ (ℓ + 1)).2.2.2.1 (y ℓ).2 *
      U ((τ ℓ).2.2.2.2, (τ ℓ).2.2.1) (y ℓ).1 * PsiD σ (y ℓ)) with hB
    set Pτ := ∏ ℓ, P (c ℓ) ((τ ℓ).1, (τ ℓ).2.1) ((τ ℓ).2.2.2.1, (τ ℓ).2.2.2.2) with hPτ
    have hsplit : ∀ x y : ZMod n → Fin N × Fin N,
        (∏ ℓ, g (τ ℓ) ℓ x y) * ∏ ℓ : ZMod n, (PsiD σ (y ℓ) * star (PsiD σ (x ℓ))) =
          Pτ * A x * B y := by
      intro x y
      have hshift : ∀ f : ZMod n → ℂ, ∏ ℓ, f (ℓ - 1) = ∏ ℓ, f ℓ := by
        intro f
        exact Fintype.prod_equiv (Equiv.subRight (1 : ZMod n)) _ _ (fun ℓ => rfl)
      have hshift' : ∀ f : ZMod n → ℂ, ∏ ℓ, f ℓ = ∏ ℓ, f (ℓ + 1) := by
        intro f
        exact (Fintype.prod_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun ℓ => rfl)).symm
      simp only [hg, hA, hB, hPτ, Finset.prod_mul_distrib]
      have h1 : ∏ ℓ, star (V (τ ℓ).1 (x (ℓ - 1)).2) = ∏ ℓ, star (V (τ (ℓ + 1)).1 (x ℓ).2) := by
        rw [hshift' (fun ℓ => star (V (τ ℓ).1 (x (ℓ - 1)).2))]
        simp only [add_sub_cancel_right]
      have h2 : ∏ ℓ, V (τ ℓ).2.2.2.1 (y (ℓ - 1)).2 = ∏ ℓ, V (τ (ℓ + 1)).2.2.2.1 (y ℓ).2 := by
        rw [hshift' (fun ℓ => V (τ ℓ).2.2.2.1 (y (ℓ - 1)).2)]
        simp only [add_sub_cancel_right]
      rw [h1, h2]
      ring
    simp only [hsplit]
    have h3 : (∑ x : ZMod n → Fin N × Fin N, ∑ y : ZMod n → Fin N × Fin N, Pτ * A x * B y) =
        Pτ * (∑ x, A x) * ∑ y, B y := by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [h3]
    have hAsum : ∑ x, A x = ∏ ℓ, star (v (τ ℓ).2.2.1 ((τ ℓ).2.1, (τ (ℓ + 1)).1)) := by
      simp only [hA]
      rw [← Fintype.prod_sum (fun ℓ (z : Fin N × Fin N) => star (V (τ (ℓ + 1)).1 z.2) *
        star (U ((τ ℓ).2.1, (τ ℓ).2.2.1) z.1) * star (PsiD σ z))]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      rw [← node_sum U V σ v hfact, star_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [star_mul', star_mul']
    have hBsum : ∑ y, B y = ∏ ℓ, v (τ ℓ).2.2.1 ((τ ℓ).2.2.2.2, (τ (ℓ + 1)).2.2.2.1) := by
      simp only [hB]
      rw [← Fintype.prod_sum (fun ℓ (z : Fin N × Fin N) => V (τ (ℓ + 1)).2.2.2.1 z.2 *
        U ((τ ℓ).2.2.2.2, (τ ℓ).2.2.1) z.1 * PsiD σ z)]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      rw [← node_sum U V σ v hfact]
    rw [hAsum, hBsum]
  -- the left side as a sum over `τ`
  have hL : (∑ x : ZMod n → Fin N × Fin N, ∑ y : ZMod n → Fin N × Fin N,
      (∏ ℓ : ZMod n, Pnew P U V (c ℓ) ((x (ℓ - 1)).2, (x ℓ).1) ((y (ℓ - 1)).2, (y ℓ).1)) *
        ∏ ℓ : ZMod n, (PsiD σ (y ℓ) * star (PsiD σ (x ℓ)))) =
      ∑ τ : ZMod n → T, (∏ ℓ, P (c ℓ) ((τ ℓ).1, (τ ℓ).2.1) ((τ ℓ).2.2.2.1, (τ ℓ).2.2.2.2)) *
        (∏ ℓ, star (v (τ ℓ).2.2.1 ((τ ℓ).2.1, (τ (ℓ + 1)).1))) *
        ∏ ℓ, v (τ ℓ).2.2.1 ((τ ℓ).2.2.2.2, (τ (ℓ + 1)).2.2.2.1) := by
    simp only [hP]
    calc (∑ x : ZMod n → Fin N × Fin N, ∑ y : ZMod n → Fin N × Fin N,
          (∑ τ : ZMod n → T, ∏ ℓ, g (τ ℓ) ℓ x y) *
            ∏ ℓ : ZMod n, (PsiD σ (y ℓ) * star (PsiD σ (x ℓ))))
        = ∑ x : ZMod n → Fin N × Fin N, ∑ y : ZMod n → Fin N × Fin N, ∑ τ : ZMod n → T,
            (∏ ℓ, g (τ ℓ) ℓ x y) * ∏ ℓ : ZMod n, (PsiD σ (y ℓ) * star (PsiD σ (x ℓ))) := by
          simp only [Finset.sum_mul]
      _ = ∑ x : ZMod n → Fin N × Fin N, ∑ τ : ZMod n → T, ∑ y : ZMod n → Fin N × Fin N,
            (∏ ℓ, g (τ ℓ) ℓ x y) * ∏ ℓ : ZMod n, (PsiD σ (y ℓ) * star (PsiD σ (x ℓ))) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ τ : ZMod n → T, ∑ x : ZMod n → Fin N × Fin N, ∑ y : ZMod n → Fin N × Fin N,
            (∏ ℓ, g (τ ℓ) ℓ x y) * ∏ ℓ : ZMod n, (PsiD σ (y ℓ) * star (PsiD σ (x ℓ))) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun τ _ => hτ τ)
  rw [hL]
  -- the right side as a sum over `(x, y, μ)`
  have hR : (∑ x : ZMod n → a × b, ∑ y : ZMod n → a × b,
      (∏ ℓ : ZMod n, P (c ℓ) ((x (ℓ - 1)).2, (x ℓ).1) ((y (ℓ - 1)).2, (y ℓ).1)) *
        ∏ ℓ : ZMod n, (∑ m, v m (y ℓ) * star (v m (x ℓ)))) =
      ∑ w : (ZMod n → a × b) × ((ZMod n → a × b) × (ZMod n → Fin M)),
        (∏ ℓ : ZMod n, P (c ℓ) ((w.1 (ℓ - 1)).2, (w.1 ℓ).1) ((w.2.1 (ℓ - 1)).2, (w.2.1 ℓ).1)) *
          ∏ ℓ : ZMod n, (v (w.2.2 ℓ) (w.2.1 ℓ) * star (v (w.2.2 ℓ) (w.1 ℓ))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  rw [hR]
  -- the change of variables `τ ↔ (x, y, μ)`
  let e : (ZMod n → T) ≃ (ZMod n → a × b) × ((ZMod n → a × b) × (ZMod n → Fin M)) :=
    { toFun := fun τ => (fun ℓ => ((τ ℓ).2.1, (τ (ℓ + 1)).1),
        fun ℓ => ((τ ℓ).2.2.2.2, (τ (ℓ + 1)).2.2.2.1), fun ℓ => (τ ℓ).2.2.1)
      invFun := fun w => fun ℓ => ((w.1 (ℓ - 1)).2, (w.1 ℓ).1, w.2.2 ℓ, (w.2.1 (ℓ - 1)).2,
        (w.2.1 ℓ).1)
      left_inv := fun τ => by
        funext ℓ
        simp only [sub_add_cancel, Prod.mk.eta]
        try rfl
      right_inv := fun w => by
        obtain ⟨x, y, μ⟩ := w
        simp only [add_sub_cancel_right, Prod.mk.eta]
        try rfl }
  refine Fintype.sum_equiv e _ _ (fun τ => ?_)
  simp only [e, Equiv.coe_fn_mk, sub_add_cancel, Finset.prod_mul_distrib]
  ring

lemma perm5 {X1 X2 X3 X4 X5 : Type} [Fintype X1] [Fintype X2] [Fintype X3] [Fintype X4]
    [Fintype X5] (F : X1 → X2 → X3 → X4 → X5 → ℂ) :
    ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ x5, F x1 x2 x3 x4 x5 =
      ∑ x4, ∑ x5, ∑ x3, ∑ x1, ∑ x2, F x1 x2 x3 x4 x5 := by
  have h1 : ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ x5, F x1 x2 x3 x4 x5 =
      ∑ t : X1 × X2 × X3 × X4 × X5, F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ x4, ∑ x5, ∑ x3, ∑ x1, ∑ x2, F x1 x2 x3 x4 x5 =
      ∑ t : X4 × X5 × X3 × X1 × X2, F t.2.2.2.1 t.2.2.2.2 t.2.2.1 t.1 t.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  let e : X1 × X2 × X3 × X4 × X5 ≃ X4 × X5 × X3 × X1 × X2 :=
    { toFun := fun t => (t.2.2.2.1, t.2.2.2.2, t.2.2.1, t.1, t.2.1)
      invFun := fun t => (t.2.2.2.1, t.2.2.2.2, t.2.2.1, t.1, t.2.1)
      left_inv := fun t => rfl
      right_inv := fun t => rfl }
  exact Fintype.sum_equiv e _ _ (fun t => rfl)

/-- `P'_c = W† P̂_c W` with `W = V ⊗ U` and `P̂_c = P_c ⊗ 1_M` (registers regrouped). -/
lemma Pnew_eq (P : Fin q → Matrix (b × a) (b × a) ℂ) (U : Matrix (a × Fin M) (Fin N) ℂ)
    (V : Matrix b (Fin N) ℂ) (c : Fin q) :
    (Matrix.of fun r s => Pnew P U V c r s) =
      (Matrix.of fun (i : b × (a × Fin M)) (r : Fin N × Fin N) => V i.1 r.1 * U i.2 r.2)ᴴ *
        (Matrix.of fun (i j : b × (a × Fin M)) =>
          P c (i.1, i.2.1) (j.1, j.2.1) * (if i.2.2 = j.2.2 then 1 else 0)) *
        (Matrix.of fun (i : b × (a × Fin M)) (r : Fin N × Fin N) => V i.1 r.1 * U i.2 r.2) := by
  ext r s
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Pnew]
  simp only [Finset.sum_mul, Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [perm5]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  rw [star_mul']
  ring

end Core

end QuantumCycleColoring.FourColor.NF

open QuantumCycleColoring.FourColor.NF

/-- §6.1, proof of Theorem 6.1, eq. (26), p.41 (Gur–Li, STOC 2027 #515), for every `q ≥ 2`:
every one-way one-round anonymous algorithm (state `ρ` on `A × B`, `q`-outcome POVM `P` on
`B_{ℓ-1} A_ℓ`) has the normal form in which every node prepares `|Ψ⟩ = vec(Λ̄) ∈ ℂ^N ⊗ ℂ^N` for a
PSD `Λ` with `‖Λ‖_F = 1` and measures a `q`-outcome POVM `P'` on `ℂ^N ⊗ ℂ^N`: the two algorithms
have the same output distribution on every directed `n`-cycle, `n ≥ 3`. -/
theorem solution (q : ℕ) (hq : 2 ≤ q) (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsDensityMatrix ρ)
    (P : Fin q → Matrix (b × a) (b × a) ℂ) (hP : FuchsVdGraaf.IsPOVM P) :
    ∃ (N : ℕ) (Λ : Matrix (Fin N) (Fin N) ℂ) (P' : Fin q → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      Λ.PosSemidef ∧ frobNorm Λ = 1 ∧ FuchsVdGraaf.IsPOVM P' ∧
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ c : ZMod n → Fin q,
        outputProb n ρ P c = outputProb n (vecConjState Λ) P' c := by 
  obtain ⟨M, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ.1
  set X : Matrix (a × Fin M) b ℂ := Matrix.of fun k β => v k.2 (k.1, β) with hX
  obtain ⟨N, σ, U, V, hσ, hU, hV, hfactX, hnorm⟩ := svd_fact X
  have hfact : ∀ α m β, v m (α, β) = ∑ i, U (α, m) i * (σ i : ℂ) * V β i :=
    fun α m β => hfactX (α, m) β
  set Λ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i => (σ i : ℂ) with hΛdef
  set P' : Fin q → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
    fun c => Matrix.of fun r s => Pnew P U V c r s with hP'def
  set W : Matrix (b × (a × Fin M)) (Fin N × Fin N) ℂ :=
    Matrix.of fun i r => V i.1 r.1 * U i.2 r.2 with hW
  set Phat : Fin q → Matrix (b × (a × Fin M)) (b × (a × Fin M)) ℂ :=
    fun c => Matrix.of fun i j => P c (i.1, i.2.1) (j.1, j.2.1) * (if i.2.2 = j.2.2 then 1 else 0)
    with hPhat
  have hP'eq : ∀ c, P' c = Wᴴ * Phat c * W := fun c => Pnew_eq P U V c
  -- the total mass of `ρ`
  have htr : ∑ m, ∑ z : a × b, ‖v m z‖ ^ 2 = 1 := by
    have h1 := hρ.2
    rw [hv, Matrix.trace_sum] at h1
    have h2 : ∀ m, (Matrix.vecMulVec (v m) (star (v m))).trace =
        ((∑ z : a × b, ‖v m z‖ ^ 2 : ℝ) : ℂ) := by
      intro m
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      push_cast
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    simp only [h2] at h1
    exact_mod_cast h1
  refine ⟨N, Λ, P', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- `Λ ⪰ 0`
    rw [hΛdef, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hσ i
  · -- `‖Λ‖_F = 1`
    have h1 : ∑ i, ∑ j, ‖Λ i j‖ ^ 2 = ∑ i, σ i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [hΛdef, Matrix.diagonal_apply, Complex.norm_real, abs_of_nonneg (hσ i)]
      · intro j _ hj
        simp [hΛdef, Matrix.diagonal_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∑ k, ∑ s, ‖X k s‖ ^ 2 = ∑ m, ∑ z : a × b, ‖v m z‖ ^ 2 := by
      simp only [hX, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [frobNorm, h1, hnorm, h2, htr, Real.sqrt_one]
  · -- `P' ⪰ 0`
    intro c
    rw [hP'eq]
    have hPhatpsd : (Phat c).PosSemidef := by
      have hk : ((P c) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
        (hP.1 c).kronecker Matrix.PosSemidef.one
      have : Phat c = ((P c) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)).submatrix
          (fun i : b × (a × Fin M) => ((i.1, i.2.1), i.2.2))
          (fun i : b × (a × Fin M) => ((i.1, i.2.1), i.2.2)) := by
        ext i j
        simp [hPhat, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [this]
      exact hk.submatrix _
    exact hPhatpsd.conjTranspose_mul_mul_same W
  · -- `Σ_c P'_c = 1`
    have hsum : ∑ c, Phat c = 1 := by
      ext i j
      rw [Matrix.sum_apply]
      simp only [hPhat, Matrix.of_apply]
      rw [← Finset.sum_mul, ← Matrix.sum_apply, hP.2]
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases h1 : i = j
      · subst h1; simp
      · by_cases h2 : i.2.2 = j.2.2
        · have h3 : (i.1, i.2.1) ≠ (j.1, j.2.1) := by
            intro h
            apply h1
            obtain ⟨i1, i2, i3⟩ := i
            obtain ⟨j1, j2, j3⟩ := j
            simp only [Prod.mk.injEq] at h h2 ⊢
            exact ⟨h.1, h.2, h2⟩
          simp [h3, h1]
        · simp [h2, h1]
    have hWW : Wᴴ * W = 1 := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hW, Matrix.of_apply,
        Fintype.sum_prod_type]
      have hVV := congrFun (congrFun hV r.1) s.1
      have hUU := congrFun (congrFun hU r.2) s.2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hVV hUU
      have : ∑ x, ∑ x_1, ∑ x_2, star (V x r.1 * U (x_1, x_2) r.2) * (V x s.1 * U (x_1, x_2) s.2) =
          (∑ β, star (V β r.1) * V β s.1) * ∑ k : a × Fin M, star (U k r.2) * U k s.2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
        rw [star_mul']
        ring
      rw [this, hVV, hUU]
      obtain ⟨r1, r2⟩ := r
      obtain ⟨s1, s2⟩ := s
      by_cases h1 : r1 = s1 <;> by_cases h2 : r2 = s2 <;> simp [Matrix.one_apply, h1, h2]
    calc ∑ c, P' c = ∑ c, Wᴴ * Phat c * W := Finset.sum_congr rfl fun c _ => hP'eq c
      _ = Wᴴ * (∑ c, Phat c) * W := by rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := by rw [hsum, Matrix.mul_one, hWW]
  · -- the output law
    intro n _ hn c
    have hρe : ∀ z w, ρ z w = ∑ m, v m z * star (v m w) := by
      intro z w
      rw [hv, Matrix.sum_apply]
      simp [Matrix.vecMulVec_apply]
    have hΨ : ∀ z w, vecConjState Λ z w = PsiD σ z * star (PsiD σ w) := by
      intro z w
      have hz : ∀ z : Fin N × Fin N, vecM (conjM Λ) z = PsiD σ z := by
        intro z
        simp only [vecM, conjM, Matrix.map_apply, hΛdef, Matrix.diagonal_apply, PsiD]
        split_ifs <;> simp
      simp only [vecConjState, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, hz]
    unfold outputProb
    congr 1
    simp only [hρe, hΨ, hP'def, Matrix.of_apply]
    exact (core n c P v U V σ hfact).symm
