-- Prove2me | solution 1 for NoLowDegTest.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:51:43.10614+00:00
-- url     : https://prove2.me/submissions/d0d56245-9fa8-4d9d-8121-1ee8f2709569

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Theorems.hex_a4.hex_88.Thm_NoLowDegTest_fact_2_7
import Theorems.hex_8d.hex_9c.Thm_NoLowDegTest_lemma_2_9
import Theorems.hex_e0.hex_4b.Thm_NoLowDegTest_lemma_3_4

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix ComplexOrder

open NoLowDegTest

namespace TNTool

open Polynomial

/-- Sum of the absolute real parts of the roots of a complex polynomial. -/
noncomputable def tnr (p : ℂ[X]) : ℝ := (p.roots.map (fun z => |z.re|)).sum

lemma tnr_mul {p r : ℂ[X]} (hp : p ≠ 0) (hr : r ≠ 0) : tnr (p * r) = tnr p + tnr r := by
  unfold tnr
  rw [Polynomial.roots_mul (mul_ne_zero hp hr), Multiset.map_add, Multiset.sum_add]

lemma tnr_X_pow (n : ℕ) : tnr ((X : ℂ[X]) ^ n) = 0 := by
  unfold tnr
  rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
    Multiset.sum_singleton, Complex.zero_re, abs_zero, smul_zero]

lemma traceNorm_eq_sum_abs {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold traceNorm
  have hB := isHermitian_conjTranspose_mul_self A
  have h1 : Aᴴ * A = cfc (fun x : ℝ => x ^ 2) A := by
    rw [cfc_pow_id A 2 hA.isSelfAdjoint, sq, hA.eq]
  have h2 : (Aᴴ * A).charpoly.roots =
      Multiset.map (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [h1, hA.charpoly_cfc_eq, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      rw [Multiset.bind_singleton]
      rfl
    · rw [Finset.prod_ne_zero_iff]
      exact fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hB.roots_charpoly_eq_eigenvalues] at h2
  have h4 := congrArg (fun s => (s.map (fun z : ℂ => Real.sqrt (RCLike.re z))).sum) h2
  simp only [Multiset.map_map, Function.comp_def, RCLike.re_to_complex,
    Complex.ofReal_re] at h4
  simp only [Finset.sum_eq_multiset_sum]
  refine h4.trans ?_
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  exact Real.sqrt_sq_eq_abs _

lemma traceNorm_eq_tnr {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = tnr A.charpoly := by
  rw [traceNorm_eq_sum_abs A hA, tnr, hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]
  congr 1

lemma traceNorm_reindex {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ ≃ κ') (A : Matrix κ κ ℂ) (hA : A.IsHermitian) :
    traceNorm (Matrix.reindex e e A) = traceNorm A := by
  have hA' : (Matrix.reindex e e A).IsHermitian := by
    simp only [Matrix.reindex_apply]
    exact hA.submatrix _
  rw [traceNorm_eq_tnr _ hA', traceNorm_eq_tnr _ hA, Matrix.charpoly_reindex]

/-- Trace norm of a block-diagonal Hermitian matrix with respect to a predicate. -/
lemma traceNorm_two_block {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ)
    (hA : A.IsHermitian) (P : X → Prop) [DecidablePred P]
    (hblk : ∀ x y, P x → ¬ P y → A x y = 0) :
    traceNorm A = traceNorm (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val) +
      traceNorm (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val) := by
  set e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have h1 : traceNorm A = traceNorm (Matrix.reindex e.symm e.symm A) :=
    (traceNorm_reindex e.symm A hA).symm
  have hblk2 : ∀ x y, ¬ P x → P y → A x y = 0 := by
    intro x y hx hy
    have := hblk y x hy hx
    have h := congrFun (congrFun hA.eq x) y
    rw [Matrix.conjTranspose_apply, this, star_zero] at h
    exact h.symm
  have h2 : Matrix.reindex e.symm e.symm A = Matrix.fromBlocks
      (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val) 0
      (A.submatrix (Subtype.val : {x // ¬ P x} → X) (Subtype.val : {x // P x} → X))
      (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · simp [e, Matrix.reindex_apply]
    · simp only [e, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      exact hblk _ _ a.2 b.2
    · simp [e, Matrix.reindex_apply]
    · simp [e, Matrix.reindex_apply]
  have hA1 : (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val).IsHermitian := hA.submatrix _
  have hA2 : (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val).IsHermitian :=
    hA.submatrix _
  have hA' : (Matrix.reindex e.symm e.symm A).IsHermitian := by
    simp only [Matrix.reindex_apply]
    exact hA.submatrix _
  rw [h1, traceNorm_eq_tnr _ hA', traceNorm_eq_tnr _ hA1, traceNorm_eq_tnr _ hA2, h2,
    Matrix.charpoly_fromBlocks_zero₁₂]
  exact tnr_mul (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero

/-- Isometric conjugation preserves the trace norm of a Hermitian matrix. -/
lemma traceNorm_conj_isometry {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (W : Matrix Y X ℂ) (hW : Wᴴ * W = 1) (B : Matrix X X ℂ)
    (hB : B.IsHermitian) : traceNorm (W * B * Wᴴ) = traceNorm B := by
  have hH : (W * B * Wᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.eq, Matrix.mul_assoc]
  rw [traceNorm_eq_tnr _ hH, traceNorm_eq_tnr _ hB]
  have h := Matrix.charpoly_mul_comm' W (B * Wᴴ)
  rw [Matrix.mul_assoc B, hW, Matrix.mul_one, ← Matrix.mul_assoc] at h
  have h' := congrArg tnr h
  rw [tnr_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    tnr_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    tnr_X_pow, tnr_X_pow] at h'
  linarith

/-- The inclusion isometry of a subtype. -/
def incl {X : Type*} [DecidableEq X] (P : X → Prop) : Matrix X {x // P x} ℂ :=
  fun x y => if x = y.1 then 1 else 0

lemma incl_isometry {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P] :
    (incl P)ᴴ * incl P = 1 := by
  ext a b
  simp only [incl, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a = b
    · subst h; simp
    · have : ¬ a.1 = b.1 := fun h' => h (Subtype.ext h')
      simp [this, h]
  · intro x _ hx
    have : ¬ x = a.1 := hx
    simp [this]
  · simp

lemma incl_mul_apply {X Z : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (M : Matrix {x // P x} Z ℂ) (x : X) (b : Z) :
    (incl P * M) x b = if hx : P x then M ⟨x, hx⟩ b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : P x
  · rw [dif_pos hx, Finset.sum_eq_single ⟨x, hx⟩]
    · simp [incl]
    · intro c _ hc
      have : ¬ x = c.1 := fun h' => hc (Subtype.ext h'.symm)
      simp [incl, this]
    · simp
  · rw [dif_neg hx]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ x = c.1 := fun h' => hx (h' ▸ c.2)
    simp [incl, this]

lemma mul_incl_conj_apply {X Z : Type*} [Fintype X] [DecidableEq X] (P : X → Prop)
    [DecidablePred P] (N : Matrix Z {x // P x} ℂ) (a : Z) (y : X) :
    (N * (incl P)ᴴ) a y = if hy : P y then N a ⟨y, hy⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : P y
  · rw [dif_pos hy, Finset.sum_eq_single ⟨y, hy⟩]
    · simp [incl]
    · intro c _ hc
      have : ¬ y = c.1 := fun h' => hc (Subtype.ext h'.symm)
      simp [incl, this]
    · simp
  · rw [dif_neg hy]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ y = c.1 := fun h' => hy (h' ▸ c.2)
    simp [incl, this]

/-- Compressing by a diagonal projection: trace norm of the compression equals that of the
submatrix. -/
lemma traceNorm_compress {X : Type*} [Fintype X] [DecidableEq X] (D : Matrix X X ℂ)
    (hD : D.IsHermitian) (P : X → Prop) [DecidablePred P] :
    traceNorm (Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0) * D *
        Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0)) =
      traceNorm (D.submatrix (Subtype.val : {x // P x} → X) Subtype.val) := by
  have key := traceNorm_conj_isometry (incl P) (incl_isometry P)
    (D.submatrix (Subtype.val : {x // P x} → X) Subtype.val) (hD.submatrix _)
  rw [← key]
  congr 1
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_incl_conj_apply]
  by_cases hy : P y
  · rw [dif_pos hy, incl_mul_apply]
    by_cases hx : P x
    · simp [hx, hy]
    · simp [hx]
  · simp [hy]

lemma proj_herm {κ : Type*} [Fintype κ] (v : κ → ℂ) : (proj v)ᴴ = proj v := by
  unfold proj
  rw [Matrix.conjTranspose_vecMulVec, star_star]

end TNTool

namespace L33

open TNTool Polynomial

lemma traceNorm_diag_real {κ : Type*} [Fintype κ] [DecidableEq κ] (μ : κ → ℝ) :
    traceNorm (Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ))) = ∑ i, |μ i| := by
  have hH : (Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [traceNorm_eq_tnr _ hH, Matrix.charpoly_diagonal, tnr, Finset.prod_eq_multiset_prod]
  have : (Finset.univ.val.map fun i => (X - C ((μ i : ℝ) : ℂ))) =
      ((Finset.univ.val.map fun i => ((μ i : ℝ) : ℂ)).map fun a => X - C a) := by
    rw [Multiset.map_map]
    rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1

lemma traceNorm_smul_herm {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) (c : ℝ) (hc : 0 ≤ c) :
    traceNorm ((c : ℂ) • A) = c * traceNorm A := by
  set U : Matrix κ κ ℂ := (hA.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2
  have hAd : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hcA : (c : ℂ) • A = U * Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) * star U := by
    have hdiag : Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) =
        (c : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    conv_lhs => rw [hAd]
  have hD : (Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hW : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hUU'
  rw [hcA, Matrix.star_eq_conjTranspose, traceNorm_conj_isometry U hW _ hD, traceNorm_diag_real,
    traceNorm_eq_sum_abs A hA, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg hc]

lemma tnr_prod {σ : Type*} (s : Finset σ) (p : σ → ℂ[X]) (hp : ∀ i, (p i).Monic) :
    tnr (∏ i ∈ s, p i) = ∑ i ∈ s, tnr (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tnr]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, tnr_mul (hp a).ne_zero
      (Polynomial.monic_prod_of_monic _ _ (fun i _ => hp i)).ne_zero, ih]

lemma traceNorm_blockDiagonal {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (M : o → Matrix m m ℂ) (hM : ∀ k, (M k).IsHermitian) :
    traceNorm (Matrix.blockDiagonal M) = ∑ k, traceNorm (M k) := by
  have hH : (Matrix.blockDiagonal M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext k
    exact (hM k).eq
  rw [traceNorm_eq_tnr _ hH]
  have hc : (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
    unfold Matrix.charpoly
    have : Matrix.charmatrix (Matrix.blockDiagonal M) =
        Matrix.blockDiagonal (fun k => Matrix.charmatrix (M k)) := by
      ext ⟨i, k⟩ ⟨j, k'⟩
      simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply]
      by_cases hk : k = k'
      · subst hk
        simp [Matrix.diagonal_apply]
      · simp [hk, Matrix.diagonal_apply]
    rw [this, Matrix.det_blockDiagonal]
  rw [hc, tnr_prod _ _ (fun k => Matrix.charpoly_monic _)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [traceNorm_eq_tnr _ (hM k)]

lemma plus_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (a b : Fin t → ι) :
    proj (tensorPow (plusState ι) t) a b = ((Fintype.card ι : ℂ) ^ t)⁻¹ := by
  unfold proj tensorPow plusState
  rw [Matrix.vecMulVec_apply, Pi.star_apply, Finset.prod_const, star_pow,
    Finset.card_univ, Fintype.card_fin, ← mul_pow]
  have h : ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) =
      (Fintype.card ι : ℂ)⁻¹ := by
    have hs : star ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) = ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv]
      exact Complex.conj_ofReal _
    rw [hs, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [h, inv_pow]

lemma rho_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (ℓ : ℕ) (M : Matrix (Fin ℓ) ι (ZMod q))
    (hM : IsGenMatrix M V) (t : ℕ) (a b : Fin t → ι) :
    rho V t a b = ((Fintype.card ι : ℂ) ^ t)⁻¹ *
      (if M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ (errVec b : ι → ZMod q) then 1 else 0) := by
  rw [NoLowDegTest.fact_2_7, NoLowDegTest.lemma_2_9 V ℓ M hM t, Matrix.sum_apply]
  simp only [synProj, Matrix.mul_diagonal, Matrix.diagonal_mul, plus_entry]
  rw [Finset.sum_eq_single (M *ᵥ (errVec a : ι → ZMod q))]
  · by_cases h : M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ (errVec b : ι → ZMod q)
    · rw [if_pos rfl, if_pos h.symm, if_pos h]
      ring
    · rw [if_pos rfl, if_neg (fun h' => h h'.symm), if_neg h]
      ring
  · intro s _ hs
    rw [if_neg (fun h => hs h.symm)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A generator matrix of `⊤` with `Fin`-indexed rows. -/
noncomputable def Mtop (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    Matrix (Fin (Fintype.card ι)) ι (ZMod q) :=
  fun i => Pi.single ((Fintype.equivFin ι).symm i) 1

lemma Mtop_gen (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) [Fact q.Prime] :
    IsGenMatrix (Mtop ι q) (⊤ : Submodule (ZMod q) (ι → ZMod q)) := by
  unfold IsGenMatrix
  have hr : Set.range (Mtop ι q) = Set.range (Pi.basisFun (ZMod q) ι) := by
    ext v
    simp only [Set.mem_range, Pi.basisFun_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨Fintype.equivFin ι j, ?_⟩
      show (Pi.single ((Fintype.equivFin ι).symm (Fintype.equivFin ι j)) (1 : ZMod q) : ι → ZMod q) =
        Pi.single j 1
      rw [Equiv.symm_apply_apply]
  rw [hr, (Pi.basisFun (ZMod q) ι).span_eq]

lemma Mtop_mulVec_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) (x : ι → ZMod q)
    (i : Fin (Fintype.card ι)) : (Mtop ι q *ᵥ x) i = x ((Fintype.equivFin ι).symm i) := by
  simp only [Matrix.mulVec, dotProduct]
  show ∑ j, (Pi.single ((Fintype.equivFin ι).symm i) (1 : ZMod q) : ι → ZMod q) j * x j = _
  simp [Pi.single_apply]

lemma Mtop_mulVec (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) (x y : ι → ZMod q) :
    Mtop ι q *ᵥ x = Mtop ι q *ᵥ y ↔ x = y := by
  constructor
  · intro h
    funext j
    have := congrFun h (Fintype.equivFin ι j)
    rw [Mtop_mulVec_apply, Mtop_mulVec_apply, Equiv.symm_apply_apply] at this
    exact this
  · rintro rfl
    rfl

lemma traceNorm_zero'' {κ : Type*} [Fintype κ] [DecidableEq κ] :
    traceNorm (0 : Matrix κ κ ℂ) = 0 := by
  have : (0 : Matrix κ κ ℂ) = Matrix.diagonal (fun _ => (((0 : ℝ) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, Matrix.diagonal_zero]
  rw [this, traceNorm_diag_real]
  simp

/-- The multiplicity `N(x) = #{a : e(a) = x}`. -/
noncomputable def Nm {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (x : ι → ZMod q) : ℕ :=
  (Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) = x).card

/-- `N_s(x) = N(x) 1{Gx = s}`. -/
noncomputable def Ns {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) (x : ι → ZMod q) : ℝ :=
  if G *ᵥ x = s then (Nm q t x : ℝ) else 0

/-- The block `K_s = n^{-t} (|√N_s⟩⟨√N_s| − diag N_s)`. -/
noncomputable def Kblk {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) :
    Matrix (ι → ZMod q) (ι → ZMod q) ℂ :=
  fun x y => ((((Fintype.card ι : ℝ) ^ t)⁻¹ *
    (Real.sqrt (Ns G t s x) * Real.sqrt (Ns G t s y) - if x = y then Ns G t s x else 0) : ℝ) : ℂ)

lemma Kblk_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) : (Kblk G t s).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold Kblk
  rw [Complex.star_def, Complex.conj_ofReal]
  congr 1
  by_cases h : x = y
  · subst h; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma nuMatrix_herm {X : Type*} [Fintype X] [DecidableEq X] (D : X → ℝ) :
    (nuMatrix D).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold nuMatrix
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    simp [mul_comm]

lemma Ns_le {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) (x : ι → ZMod q) :
    Ns G t s x ≤ ((Finset.univ.filter fun a : Fin t → ι =>
      G *ᵥ (errVec a : ι → ZMod q) = s).card : ℝ) := by
  unfold Ns Nm
  split_ifs with h
  · exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [ha, h])
  · exact Nat.cast_nonneg _

lemma Ns_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) (x : ι → ZMod q) :
    0 ≤ Ns G t s x := by
  unfold Ns
  split_ifs <;> simp

lemma block_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) :
    ((synProb G t s : ℝ) : ℂ) • nuMatrix (condLaw G t s) = Kblk G t s := by
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold nuMatrix Kblk
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  set T : ℝ := ((Finset.univ.filter fun a : Fin t → ι =>
      G *ᵥ (errVec a : ι → ZMod q) = s).card : ℝ) with hT
  set c : ℝ := ((Fintype.card ι : ℝ) ^ t)⁻¹ with hc
  have hS : synProb G t s = T * c := by
    unfold synProb; rw [div_eq_mul_inv]
  have hE : ∀ z, condLaw G t s z = Ns G t s z * c / (T * c) := by
    intro z
    unfold condLaw Ns errorProb Nm
    rw [hS]
    split_ifs
    · rw [div_eq_mul_inv ((Finset.univ.filter _).card : ℝ)]
    · simp
  have hc0 : 0 ≤ c := by positivity
  have hT0 : 0 ≤ T := by positivity
  have key : synProb G t s * (Real.sqrt (condLaw G t s x) * Real.sqrt (condLaw G t s y) -
      (if x = y then condLaw G t s x else 0)) =
      c * (Real.sqrt (Ns G t s x) * Real.sqrt (Ns G t s y) - if x = y then Ns G t s x else 0) := by
    rw [hS, hE x, hE y]
    rcases eq_or_lt_of_le hc0 with hc' | hc'
    · rw [← hc']; simp
    rcases eq_or_lt_of_le hT0 with hT' | hT'
    · have h1 : Ns G t s x = 0 := by
        have := Ns_le G t s x
        rw [← hT] at this
        linarith [Ns_nonneg G t s x]
      have h2 : Ns G t s y = 0 := by
        have := Ns_le G t s y
        rw [← hT] at this
        linarith [Ns_nonneg G t s y]
      rw [h1, h2, ← hT']
      simp
    have e1 : ∀ z, Ns G t s z * c / (T * c) = Ns G t s z / T := by
      intro z
      field_simp
    rw [e1, e1, Real.sqrt_div' _ hT'.le, Real.sqrt_div' _ hT'.le]
    have hsT2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT'.le
    have hsT0 : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT').ne'
    split_ifs
    · field_simp
      simp only [hsT2]
      ring
    · field_simp
      simp only [hsT2]
      ring
  have := congrArg Complex.ofReal key
  rw [← this]
  push_cast
  split_ifs <;> push_cast <;> ring

/-- The index set `Y = {(x, s) : Gx = s, N(x) > 0}`. -/
def Ypred {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (p : (ι → ZMod q) × (Fin k → ZMod q)) : Prop :=
  G *ᵥ p.1 = p.2 ∧ 0 < Nm q t p.1

noncomputable instance Ypred_dec {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : DecidablePred (Ypred G t) := fun p => by
  unfold Ypred
  infer_instance

/-- The isometry `W|x,s⟩ = N(x)^{-1/2} ∑_{e(a) = x} |a⟩`. -/
noncomputable def Wmat {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : Matrix (Fin t → ι) {p // Ypred G t p} ℂ :=
  fun a p => if (errVec a : ι → ZMod q) = p.1.1 then (((Real.sqrt (Nm q t p.1.1))⁻¹ : ℝ) : ℂ) else 0

lemma Nm_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (a : Fin t → ι) :
    0 < Nm q t (errVec a : ι → ZMod q) :=
  Finset.card_pos.mpr ⟨a, by simp⟩

/-- The point `(e(a), G e(a)) ∈ Y`. -/
def pt {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (a : Fin t → ι) : {p // Ypred G t p} :=
  ⟨((errVec a : ι → ZMod q), G *ᵥ (errVec a : ι → ZMod q)), rfl, Nm_pos q t a⟩

lemma Ypred_ext {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (p p' : {p // Ypred G t p}) (h : p.1.1 = p'.1.1) :
    p = p' := by
  apply Subtype.ext
  apply Prod.ext h
  rw [← p.2.1, ← p'.2.1, h]

lemma Wmat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (a : Fin t → ι) (p : {p // Ypred G t p}) :
    Wmat G t a p = if p = pt G t a then
      (((Real.sqrt (Nm q t (errVec a : ι → ZMod q)))⁻¹ : ℝ) : ℂ) else 0 := by
  unfold Wmat
  by_cases h : (errVec a : ι → ZMod q) = p.1.1
  · have hp : p = pt G t a := Ypred_ext G t p (pt G t a) h.symm
    rw [if_pos h, if_pos hp, h]
  · have hp : p ≠ pt G t a := by
      intro hp
      apply h
      rw [hp]
      rfl
    rw [if_neg h, if_neg hp]

lemma Wmat_star {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (a : Fin t → ι) (p : {p // Ypred G t p}) :
    star (Wmat G t a p) = Wmat G t a p := by
  unfold Wmat
  split_ifs
  · rw [Complex.star_def, Complex.conj_ofReal]
  · simp

lemma Wmat_iso {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : (Wmat G t)ᴴ * Wmat G t = 1 := by
  ext p p'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hpp : p = p'
  · subst hpp
    rw [if_pos rfl]
    have e : ∀ a, star (Wmat G t a p) * Wmat G t a p =
        if (errVec a : ι → ZMod q) = p.1.1 then (((Nm q t p.1.1 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
      intro a
      unfold Wmat
      split_ifs
      · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp
    simp only [e]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hN : (Nm q t p.1.1 : ℝ) ≠ 0 := by
      have := p.2.2
      exact_mod_cast this.ne'
    have : ((Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) = p.1.1).card : ℂ) =
        ((Nm q t p.1.1 : ℝ) : ℂ) := by
      unfold Nm
      push_cast
      rfl
    rw [this, ← Complex.ofReal_mul, mul_inv_cancel₀ hN, Complex.ofReal_one]
  · rw [if_neg hpp]
    apply Finset.sum_eq_zero
    intro a _
    unfold Wmat
    by_cases h1 : (errVec a : ι → ZMod q) = p.1.1
    · by_cases h2 : (errVec a : ι → ZMod q) = p'.1.1
      · exact absurd (Ypred_ext G t p p' (h1.symm.trans h2)) hpp
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1]
      simp

lemma Ns_zero_of_not {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (y : (ι → ZMod q) × (Fin k → ZMod q))
    (hy : ¬ Ypred G t y) : Ns G t y.2 y.1 = 0 := by
  unfold Ns
  split_ifs with h
  · have : ¬ 0 < Nm q t y.1 := fun h' => hy ⟨h, h'⟩
    have h0 : Nm q t y.1 = 0 := by omega
    rw [h0, Nat.cast_zero]
  · rfl

lemma BD_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (x y : (ι → ZMod q) × (Fin k → ZMod q))
    (hy : ¬ Ypred G t y) : Matrix.blockDiagonal (Kblk G t) x y = 0 := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rw [Matrix.blockDiagonal_apply]
  simp only
  split_ifs with h
  · subst h
    have h0 := Ns_zero_of_not G t (y1, x2) hy
    simp only at h0
    unfold Kblk
    rw [h0, Real.sqrt_zero, mul_zero]
    by_cases hxy : x1 = y1
    · subst hxy
      rw [if_pos rfl, h0]
      simp
    · rw [if_neg hxy]
      simp
  · rfl

lemma BD_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : (Matrix.blockDiagonal (Kblk G t)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext s
  exact (Kblk_herm G t s).eq

lemma trace_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) :
    traceNorm ((Matrix.blockDiagonal (Kblk G t)).submatrix
      (Subtype.val : {p // Ypred G t p} → _) Subtype.val) =
      traceNorm (Matrix.blockDiagonal (Kblk G t)) := by
  classical
  rw [traceNorm_two_block (Matrix.blockDiagonal (Kblk G t)) (BD_herm G t) (Ypred G t)
    (fun x y _ hy => BD_zero G t x y hy)]
  have hz : (Matrix.blockDiagonal (Kblk G t)).submatrix
      (Subtype.val : {p // ¬ Ypred G t p} → _) (Subtype.val : {p // ¬ Ypred G t p} → _) = 0 := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.zero_apply]
    exact BD_zero G t x.1 y.1 y.2
  rw [hz, traceNorm_zero'', add_zero]

lemma real_id1 (Na Nb c : ℝ) (ha : 0 < Na) (hb : 0 < Nb) :
    (Real.sqrt Na)⁻¹ * (c * (Real.sqrt Na * Real.sqrt Nb - 0)) * (Real.sqrt Nb)⁻¹ = c := by
  have h1 : Real.sqrt Na ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have h2 : Real.sqrt Nb ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp
  ring

lemma real_id2 (Na c : ℝ) (ha : 0 < Na) :
    (Real.sqrt Na)⁻¹ * (c * (Real.sqrt Na * Real.sqrt Na - Na)) * (Real.sqrt Na)⁻¹ = 0 := by
  rw [Real.mul_self_sqrt ha.le, sub_self, mul_zero, mul_zero, zero_mul]

lemma D_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) (a b : Fin t → ι) :
    (rho C t - rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) a b =
      ∑ j : {p // Ypred G t p}, (∑ i : {p // Ypred G t p}, Wmat G t a i *
        Matrix.blockDiagonal (Kblk G t) i.1 j.1) * star (Wmat G t b j) := by
  rw [Matrix.sub_apply, rho_entry C k G hG t a b,
    rho_entry ⊤ (Fintype.card ι) (Mtop ι q) (Mtop_gen ι q) t a b]
  simp only [Wmat_star]
  simp only [Wmat_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [pt, Matrix.blockDiagonal_apply]
  have hNa : (0 : ℝ) < Nm q t (errVec a : ι → ZMod q) := by exact_mod_cast Nm_pos q t a
  have hNb : (0 : ℝ) < Nm q t (errVec b : ι → ZMod q) := by exact_mod_cast Nm_pos q t b
  by_cases hG' : G *ᵥ (errVec a : ι → ZMod q) = G *ᵥ (errVec b : ι → ZMod q)
  · rw [if_pos hG', if_pos hG']
    unfold Kblk Ns
    rw [if_pos rfl, if_pos hG'.symm]
    by_cases he : (errVec a : ι → ZMod q) = errVec b
    · rw [if_pos he, if_pos ((Mtop_mulVec ι q _ _).mpr he)]
      rw [← he, ← Complex.ofReal_mul, ← Complex.ofReal_mul, real_id2 _ _ hNa]
      simp
    · rw [if_neg he, if_neg (fun h => he ((Mtop_mulVec ι q _ _).mp h))]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, real_id1 _ _ _ hNa hNb]
      push_cast
      ring
  · rw [if_neg hG', if_neg hG']
    have he : ¬ Mtop ι q *ᵥ (errVec a : ι → ZMod q) = Mtop ι q *ᵥ errVec b := by
      intro h
      apply hG'
      rw [(Mtop_mulVec ι q _ _).mp h]
    rw [if_neg he]
    simp

end L33

open TNTool L33 in
theorem lemma33 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) :
    traceNorm (rho C t - rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) / 2 =
      (∑ s : Fin k → ZMod q,
        if 0 < synProb G t s then synProb G t s * nu (condLaw G t s) else 0) := by
  have key := traceNorm_conj_isometry (Wmat G t) (Wmat_iso G t) _
    ((BD_herm G t).submatrix (Subtype.val : {p // Ypred G t p} → _))
  have h1 : traceNorm (rho C t - rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) =
      traceNorm ((Matrix.blockDiagonal (Kblk G t)).submatrix
        (Subtype.val : {p // Ypred G t p} → _) Subtype.val) := by
    rw [← key]
    congr 1
    ext a b
    rw [D_eq C k G hG t a b, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rw [h1, trace_sub G t, traceNorm_blockDiagonal _ (Kblk_herm G t), Finset.sum_div]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hS0 : 0 ≤ synProb G t s := by unfold synProb; positivity
  rw [← block_eq G t s, traceNorm_smul_herm _ (nuMatrix_herm _) _ hS0]
  unfold nu
  split_ifs with h
  · ring
  · have : synProb G t s = 0 := le_antisymm (not_lt.mp h) hS0
    rw [this]
    ring

lemma exists_gen {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) :
    ∃ k : ℕ, ∃ G : Matrix (Fin k) ι (ZMod q), IsGenMatrix G C := by
  classical
  refine ⟨Fintype.card C, fun i => ((Fintype.equivFin C).symm i : ι → ZMod q), ?_⟩
  unfold IsGenMatrix
  have h : Set.range (fun i => ((Fintype.equivFin C).symm i : ι → ZMod q)) =
      (C : Set (ι → ZMod q)) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin C).symm i).2
    · intro hv
      exact ⟨Fintype.equivFin C ⟨v, hv⟩, by simp⟩
  rw [h, Submodule.span_eq]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    traceNorm (rho C t - rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) / 2 ≤
      Real.sqrt (1 - pDecode t (dualCode C) ^ 2) := by
  obtain ⟨k, G, hG⟩ := exists_gen C
  rw [lemma33 C k G hG t]
  exact NoLowDegTest.lemma_3_4 C k G hG t
