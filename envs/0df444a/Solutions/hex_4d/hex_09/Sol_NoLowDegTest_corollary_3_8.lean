-- Prove2me | solution 1 for NoLowDegTest.corollary_3_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:58:29.424485+00:00
-- url     : https://prove2.me/submissions/65cc3e51-cd15-42c0-be93-a42a52d75c93

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar
import Theorems.hex_66.hex_43.Thm_NoLowDegTest_theorem_3_2
import Theorems.hex_27.hex_e8.Thm_NoLowDegTest_theorem_3_7

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix ComplexOrder MeasureTheory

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

namespace L42

/-- The spectral form `U diag(f(λ)) U†` of a Hermitian matrix. -/
noncomputable def F {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : Matrix κ κ ℂ :=
  (hA.eigenvectorUnitary : Matrix κ κ ℂ) * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix κ κ ℂ)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (hA : A.IsHermitian)

lemma cfc_eq_F (f : ℝ → ℝ) : cfc f A = F hA f := by
  rw [hA.cfc_eq f]
  unfold Matrix.IsHermitian.cfc F
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma UU : star (hA.eigenvectorUnitary : Matrix κ κ ℂ) * (hA.eigenvectorUnitary : Matrix κ κ ℂ) = 1 :=
  Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2

lemma UU' : (hA.eigenvectorUnitary : Matrix κ κ ℂ) * star (hA.eigenvectorUnitary : Matrix κ κ ℂ) = 1 :=
  Unitary.mul_star_self_of_mem (hA.eigenvectorUnitary).2

lemma F_mul (f g : ℝ → ℝ) : F hA f * F hA g = F hA (fun x => f x * g x) := by
  unfold F
  set U := (hA.eigenvectorUnitary : Matrix κ κ ℂ)
  have h := UU hA
  calc U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * star U *
        (U * diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ)) * star U)
      = U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        ring

lemma F_id : F hA (fun x => x) = A := by
  have := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  unfold F
  conv_rhs => rw [this]
  rfl

lemma F_const (c : ℝ) : F hA (fun _ => c) = (c : ℂ) • 1 := by
  unfold F
  have : Matrix.diagonal (fun _ : κ => ((c : ℝ) : ℂ)) = (c : ℂ) • 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, h]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, UU' hA]

lemma F_congr (f g : ℝ → ℝ) (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    F hA f = F hA g := by
  unfold F
  congr 3
  funext i
  rw [h i]

lemma F_herm (f : ℝ → ℝ) : (F hA f)ᴴ = F hA f := by
  unfold F
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have : (star fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) = fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp
  rw [this]

lemma F_trace (f : ℝ → ℝ) : (F hA f).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold F
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, UU hA, Matrix.one_mul, Matrix.trace_diagonal]

lemma F_form (f : ℝ → ℝ) (x : κ → ℂ) :
    star x ⬝ᵥ (F hA f *ᵥ x) = ∑ i, ((f (hA.eigenvalues i) * ‖(star (hA.eigenvectorUnitary : Matrix κ κ ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  unfold F
  set U := (hA.eigenvectorUnitary : Matrix κ κ ℂ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hv : star x ᵥ* U = star (star U *ᵥ x) := by
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hv]
  set y := star U *ᵥ x
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, Pi.star_apply]
  push_cast
  rw [Complex.star_def, mul_left_comm, Complex.conj_mul']

lemma F_psd (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (F hA f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · exact F_herm hA f
  · rw [F_form]
    rw [← Complex.ofReal_sum]
    exact Complex.zero_le_real.mpr (Finset.sum_nonneg (fun i _ => mul_nonneg (hf i) (sq_nonneg _)))

end L42


namespace L38

open TNTool L42

/-- `sign x ∈ {±1}`. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma traceNorm_eq_trace_sgn {κ : Type*} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℂ)
    (hD : D.IsHermitian) : traceNorm D = (F hD sgn * D).trace.re := by
  rw [traceNorm_eq_sum_abs D hD]
  calc ∑ i, |hD.eigenvalues i| = (F hD (fun x => sgn x * x)).trace.re := by
        rw [F_trace, ← Complex.ofReal_sum, Complex.ofReal_re]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold sgn
        split_ifs with h
        · rw [abs_of_nonneg h, one_mul]
        · rw [abs_of_neg (not_le.mp h)]; ring
    _ = (F hD sgn * D).trace.re := by
        rw [show F hD sgn * D = F hD sgn * F hD (fun x => x) by rw [F_id], F_mul]

lemma form_sgn_le {κ : Type*} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℂ)
    (hD : D.IsHermitian) (x : κ → ℂ) :
    |(star x ⬝ᵥ (F hD sgn *ᵥ x)).re| ≤ (star x ⬝ᵥ x).re := by
  rw [F_form, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hx : (star x ⬝ᵥ x).re =
      ∑ i, ‖(star (hD.eigenvectorUnitary : Matrix κ κ ℂ) *ᵥ x) i‖ ^ 2 := by
    have h1 := F_form hD (fun _ => 1) x
    rw [F_const, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at h1
    simp only [one_mul] at h1
    have h2 : ((1 : ℝ) : ℂ) • (star x ⬝ᵥ x) = star x ⬝ᵥ x := by simp
    rw [h2] at h1
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
  rw [abs_mul]
  unfold sgn
  split_ifs <;> simp

lemma trace_mul_le_traceNorm {κ : Type*} [Fintype κ] [DecidableEq κ] (D A : Matrix κ κ ℂ)
    (hD : D.IsHermitian) (hA : A.IsHermitian) : (F hD sgn * A).trace.re ≤ traceNorm A := by
  set V := (hA.eigenvectorUnitary : Matrix κ κ ℂ) with hV
  have hVV : star V * V = 1 := UU hA
  have hA' : A = V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star V := by
    conv_lhs => rw [← F_id hA]
    rfl
  set S := F hD sgn with hS
  have htr : (S * A).trace = ∑ i, (star V * S * V) i i * ((hA.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [hA']
    have : S * (V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star V) =
        (S * V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) * star V := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    unfold Matrix.trace
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr, Complex.re_sum, traceNorm_eq_sum_abs A hA]
  apply Finset.sum_le_sum
  intro i _
  set col : κ → ℂ := fun k => V k i with hcol
  have hentry : (star V * S * V) i i = star col ⬝ᵥ (S *ᵥ col) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.star_apply, Pi.star_apply, hcol,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  have hunit : (star col ⬝ᵥ col).re = 1 := by
    have h1 : star col ⬝ᵥ col = (star V * V) i i := by
      simp only [Matrix.mul_apply, dotProduct, Matrix.star_apply, Pi.star_apply, hcol]
    rw [h1, hVV, Matrix.one_apply_eq, Complex.one_re]
  have hb := form_sgn_le D hD col
  rw [hunit, ← hentry] at hb
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc ((star V * S * V) i i).re * hA.eigenvalues i ≤ |((star V * S * V) i i).re * hA.eigenvalues i| :=
        le_abs_self _
    _ = |((star V * S * V) i i).re| * |hA.eigenvalues i| := abs_mul _ _
    _ ≤ 1 * |hA.eigenvalues i| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = |hA.eigenvalues i| := one_mul _

lemma traceNorm_add_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  have hD : (A + B).IsHermitian := hA.add hB
  rw [traceNorm_eq_trace_sgn (A + B) hD, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (trace_mul_le_traceNorm _ A hD hA) (trace_mul_le_traceNorm _ B hD hB)

end L38

open TNTool L42 L38 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    traceNorm (rho C t - rhoHaar ι t) / 2 ≤
      Real.sqrt (1 - pDecode t (dualCode C) ^ 2) + (t : ℝ) * ((t : ℝ) - 1) / (Fintype.card ι : ℝ) := by
  classical
  have hC : (rho C t).IsHermitian := by
    unfold rho
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    congr 1
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      exact proj_herm _
  have hT : (rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t).IsHermitian := by
    unfold rho
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    congr 1
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      exact proj_herm _
  have hH : (rhoHaar ι t).IsHermitian := by
    ext a b
    rw [Matrix.conjTranspose_apply]
    unfold rhoHaar
    rw [Complex.star_def, ← integral_conj]
    congr 1
    funext ψ
    unfold proj
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
  have hsplit : rho C t - rhoHaar ι t = (rho C t - rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) +
      (rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t - rhoHaar ι t) := by abel
  rw [hsplit]
  have h1 := NoLowDegTest.theorem_3_2 C t
  have h2 := NoLowDegTest.theorem_3_7 (ι := ι) (q := q) t
  have h3 := traceNorm_add_le _ _ (hC.sub hT) (hT.sub hH)
  linarith
