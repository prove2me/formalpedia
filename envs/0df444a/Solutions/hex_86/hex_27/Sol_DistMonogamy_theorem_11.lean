-- Prove2me | solution 1 for DistMonogamy.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:59:13.523734+00:00
-- url     : https://prove2.me/submissions/ef1f1ee0-e309-4d6a-b20f-f6cf590b3e55

import Mathlib
import Definitions.hex_60.hex_f6.Def_DistMonogamy_Quantum
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible
import Definitions.hex_ea.hex_1e.Def_DistMonogamy_Simulates
import Theorems.hex_60.hex_70.Thm_DistMonogamy_lemma_5
import Theorems.hex_64.hex_4e.Thm_DistMonogamy_lemma_6
import Theorems.hex_2b.hex_a1.Thm_DistMonogamy_lemma_7
import Theorems.hex_96.hex_bb.Thm_DistMonogamy_corollary_4
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta
import Theorems.hex_61.hex_12.Thm_DistMonogamy_appendix_A_rST
import Theorems.hex_fa.hex_00.Thm_DistMonogamy_corollary_16

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix MatrixMap Kronecker
open scoped ComplexOrder

namespace DistMonogamy
namespace T10

section TraceNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spec {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

lemma roots_eq (f : n → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  rw [Finset.prod_eq_multiset_prod]
  have h : Multiset.map (fun i => Polynomial.X - Polynomial.C (f i)) Finset.univ.val =
      Multiset.map (fun a => Polynomial.X - Polynomial.C a) (Multiset.map f Finset.univ.val) := by
    rw [Multiset.map_map]
    rfl
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

/-- the trace norm of a Hermitian matrix is the sum of the absolute eigenvalues -/
lemma traceNorm_herm (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold traceNorm
  set hY := Matrix.isHermitian_conjTranspose_mul_self X
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hX.eigenvectorUnitary
  have hY2 : Xᴴ * X = U * (Matrix.diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) * star U) := by
    rw [hX.eq]
    conv_lhs => rw [spec hX]
    have : Matrix.diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      push_cast
      ring
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  have hcp : (Xᴴ * X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (((hX.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
    rw [hY2, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  have hroots := hY.roots_charpoly_eq_eigenvalues
  rw [hcp, roots_eq] at hroots
  have hsum := congrArg (fun s : Multiset ℂ => (s.map (fun z => Real.sqrt z.re)).sum) hroots
  have hc : ∀ r : ℝ, (RCLike.ofReal r : ℂ).re = r := fun r => RCLike.ofReal_re (K := ℂ) r
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, hc] at hsum
  rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.sqrt_sq_eq_abs]

/-- variational bound: `Tr[M X] ≤ ‖X‖₁/2` for `0 ≤ M ≤ 1` and traceless Hermitian `X` -/
lemma tr_mul_le (M : Matrix n n ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (htr : X.trace = 0) :
    (M * X).trace.re ≤ traceNorm X / 2 := by
  rw [traceNorm_herm X hX]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hX.eigenvectorUnitary
  set N := star U * M * U with hN
  have hNpsd : N.PosSemidef := by
    have := hM.conjTranspose_mul_mul_same U
    rwa [← Matrix.star_eq_conjTranspose] at this
  have hN1psd : (1 - N).PosSemidef := by
    have := hM1.conjTranspose_mul_mul_same U
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU] at this
    exact this
  have htrMX : (M * X).trace = ∑ i, N i i * ((hX.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [spec hX]
    rw [show M * (U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) =
        (M * U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) * star U by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hN]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  have hsum0 : ∑ i, hX.eigenvalues i = 0 := by
    have h := hX.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h2 := congrArg Complex.re h
    simp [Complex.re_sum] at h2
    linarith
  have hdiag : ∀ i, 0 ≤ (N i i).re ∧ (N i i).re ≤ 1 ∧ (N i i).im = 0 := by
    intro i
    have h1 := hNpsd.diag_nonneg (i := i)
    have h2 := hN1psd.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h2
    rw [Complex.nonneg_iff] at h1 h2
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h2
    refine ⟨h1.1, by linarith [h2.1], h1.2.symm⟩
  rw [htrMX, Complex.re_sum]
  have hterm : ∀ i, (N i i * ((hX.eigenvalues i : ℝ) : ℂ)).re ≤
      (hX.eigenvalues i + |hX.eigenvalues i|) / 2 := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hdiag i
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rcases le_or_gt 0 (hX.eigenvalues i) with hl | hl
    · rw [abs_of_nonneg hl]
      nlinarith
    · rw [abs_of_neg hl]
      nlinarith
  calc ∑ i, (N i i * ((hX.eigenvalues i : ℝ) : ℂ)).re
      ≤ ∑ i, (hX.eigenvalues i + |hX.eigenvalues i|) / 2 := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (∑ i, hX.eigenvalues i + ∑ i, |hX.eigenvalues i|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = (∑ i, |hX.eigenvalues i|) / 2 := by rw [hsum0, zero_add]

lemma variational (ρ σ M : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : ρ.trace = σ.trace) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    (M * (ρ - σ)).trace.re ≤ traceDist ρ σ := by
  unfold traceDist
  apply tr_mul_le M hM hM1 (ρ - σ) (hρ.sub hσ)
  rw [Matrix.trace_sub, htr, sub_self]

end TraceNorm

section Proj

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma proj_psd (P : Matrix n n ℂ) (hH : Pᴴ = P) (hI : P * P = P) : P.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hH, hI] at this

lemma proj_compl_psd (P : Matrix n n ℂ) (hH : Pᴴ = P) (hI : P * P = P) : (1 - P).PosSemidef := by
  apply proj_psd
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hI]
    abel

/-- `Tr[M X] ≥ 0` for positive semidefinite `M`, `X` -/
lemma trace_mul_psd_nonneg (M X : Matrix n n ℂ) (hM : M.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (M * X).trace.re := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  have h := hM.dotProduct_mulVec_nonneg (v k)
  have h2 : (M * vecMulVec (v k) (star (v k))).trace = star (v k) ⬝ᵥ (M *ᵥ v k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [h2]
  exact (Complex.nonneg_iff.mp h).1

end Proj

section Kron

lemma kron_id_left_apply {A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] (Φ : MatrixMap C B ℂ) (X : Matrix (A × C) (A × C) ℂ)
    (a a' : A) (b b' : B) :
    (MatrixMap.id A ℂ ⊗ₖₘ Φ) X (a, b) (a', b') =
      ∑ c, ∑ c', Φ (Matrix.single c c' 1) b b' * X (a, c) (a', c') := by
  rw [kron_def]
  simp [MatrixMap.id, Matrix.single_apply, ite_and]

lemma kron_single_apply {W₁ W₂ B D : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] [Fintype B] [Fintype D]
    (R : MatrixMap W₁ B ℂ) (R' : MatrixMap W₂ D ℂ) (u u' : W₁ × W₂) (b b' : B) (d d' : D) :
    (R ⊗ₖₘ R') (Matrix.single u u' 1) (b, d) (b', d') =
      R (Matrix.single u.1 u'.1 1) b b' * R' (Matrix.single u.2 u'.2 1) d d' := by
  have h : (Matrix.single u u' (1 : ℂ)) = Matrix.single u.1 u'.1 1 ⊗ₖ Matrix.single u.2 u'.2 1 := by
    rw [single_kronecker_single, mul_one]
  rw [h, kron_map_of_kron_state]
  rfl

lemma tp_single {W B : Type*} [Fintype W] [DecidableEq W] [Fintype B] (R : MatrixMap W B ℂ)
    (hR : R.IsTracePreserving) (w w' : W) :
    ∑ b, R (Matrix.single w w' 1) b b = if w = w' then 1 else 0 := by
  have h := hR (Matrix.single w w' 1)
  have h2 : (R (Matrix.single w w' 1)).trace = ∑ b, R (Matrix.single w w' 1) b b := rfl
  rw [← h2, h]
  by_cases hw : w = w'
  · subst hw
    rw [Matrix.trace_single_eq_same, if_pos rfl]
  · rw [if_neg hw]
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro x _
    simp only [Matrix.diag, Matrix.single_apply]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hw (h1.trans h2.symm)

end Kron

section Glue

variable {n : ℕ} {m : Fin n → ℕ}

/-- configurations off `S` split into configurations on `T` and off `S ∪ T` -/
def splitT (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ((i : {i // i ∈ T}) → Fin (m i)) × ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i)) ≃
      ((i : {i // i ∉ S}) → Fin (m i)) where
  toFun p := fun i => if h : i.1 ∈ T then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, i.2, h⟩
  invFun y := (fun i => y ⟨i.1, fun hS => Finset.disjoint_left.mp hST hS i.2⟩,
    fun i => y ⟨i.1, i.2.1⟩)
  left_inv p := by
    obtain ⟨p1, p2⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext i
      simp [i.2]
    · funext i
      simp [i.2.2]
  right_inv y := by
    funext i
    by_cases h : i.1 ∈ T <;> simp [h]

lemma glue_splitT (S T : Finset (Fin n)) (hST : Disjoint S T)
    (x : (i : {i // i ∈ S}) → Fin (m i)) (p : ((i : {i // i ∈ T}) → Fin (m i)) ×
      ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i))) :
    glue (b := fun i => Fin (m i)) S x (splitT S T hST p) =
      glue₂ (b := fun i => Fin (m i)) S T x p.1 p.2 := by
  funext i
  unfold glue glue₂ splitT
  by_cases hS : i ∈ S
  · simp [hS]
  · simp [hS]

/-- configurations off `T` split into configurations on `S` and off `S ∪ T` -/
def splitS (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i)) ≃
      ((i : {i // i ∉ T}) → Fin (m i)) where
  toFun p := fun i => if h : i.1 ∈ S then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, h, i.2⟩
  invFun y := (fun i => y ⟨i.1, fun hT => Finset.disjoint_left.mp hST i.2 hT⟩,
    fun i => y ⟨i.1, i.2.2⟩)
  left_inv p := by
    obtain ⟨p1, p2⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext i
      simp [i.2]
    · funext i
      simp [i.2.1]
  right_inv y := by
    funext i
    by_cases h : i.1 ∈ S <;> simp [h]

lemma glue_splitS (S T : Finset (Fin n)) (hST : Disjoint S T)
    (y : (i : {i // i ∈ T}) → Fin (m i)) (p : ((i : {i // i ∈ S}) → Fin (m i)) ×
      ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i))) :
    glue (b := fun i => Fin (m i)) T y (splitS S T hST p) =
      glue₂ (b := fun i => Fin (m i)) S T p.1 y p.2 := by
  funext i
  unfold glue glue₂ splitS
  by_cases hT : i ∈ T
  · have hS : i ∉ S := fun hS => Finset.disjoint_left.mp hST hS hT
    simp [hT, hS]
  · by_cases hS : i ∈ S
    · simp [hT, hS]
    · simp [hT, hS]

variable {d : ℕ}

lemma marg2_trT (S T : Finset (Fin n)) (hST : Disjoint S T)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (a a' : Fin d) (x x' : (i : {i // i ∈ S}) → Fin (m i)) :
    ∑ y, marginal₂ S T σ (a, (x, y)) (a', (x', y)) = marginal S σ (a, x) (a', x') := by
  unfold marginal₂ marginal
  rw [← Fintype.sum_equiv (splitT S T hST) _ _ (fun p => rfl), Fintype.sum_prod_type]
  simp only [glue_splitT]

lemma marg2_trS (S T : Finset (Fin n)) (hST : Disjoint S T)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (a a' : Fin d) (y y' : (i : {i // i ∈ T}) → Fin (m i)) :
    ∑ x, marginal₂ S T σ (a, (x, y)) (a', (x, y')) = marginal T σ (a, y) (a', y') := by
  unfold marginal₂ marginal
  rw [← Fintype.sum_equiv (splitS S T hST) _ _ (fun p => rfl), Fintype.sum_prod_type]
  simp only [glue_splitS]

end Glue

section Pos

variable {n d : ℕ} {m : Fin n → ℕ}

lemma marg2_psd (S T : Finset (Fin n))
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : σ.PosSemidef) : (marginal₂ S T σ).PosSemidef := by
  have h : marginal₂ S T σ = ∑ z : ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i)),
      σ.submatrix (fun x => (x.1, glue₂ (b := fun i => Fin (m i)) S T x.2.1 x.2.2 z))
        (fun x => (x.1, glue₂ (b := fun i => Fin (m i)) S T x.2.1 x.2.2 z)) := by
    ext x x'
    simp [marginal₂, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun z _ => hσ.submatrix _)

lemma marg_psd (S : Finset (Fin n))
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : σ.PosSemidef) : (marginal S σ).PosSemidef := by
  have h : marginal S σ = ∑ y : ((i : {i // i ∉ S}) → Fin (m i)),
      σ.submatrix (fun x => (x.1, glue (b := fun i => Fin (m i)) S x.2 y))
        (fun x => (x.1, glue (b := fun i => Fin (m i)) S x.2 y)) := by
    ext x x'
    simp [marginal, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun z _ => hσ.submatrix _)

lemma marg_trace (S : Finset (Fin n))
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ) :
    (marginal S σ).trace = σ.trace := by
  have key : ∀ f : ((i : Fin n) → Fin (m i)) → ℂ,
      ∑ x : (i : {i // i ∈ S}) → Fin (m i), ∑ y : (i : {i // i ∉ S}) → Fin (m i),
        f (glue (b := fun i => Fin (m i)) S x y) = ∑ b, f b := by
    intro f
    rw [← Fintype.sum_prod_type' (f := fun x y => f (glue (b := fun i => Fin (m i)) S x y))]
    exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun i => Fin (m i))).symm
      _ _ (fun p => rfl)
  simp only [Matrix.trace, Matrix.diag, marginal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact key (fun b => σ (a, b) (a, b))

end Pos

section Eff

variable {X Y κ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype κ]

lemma of_kraus_apply (K : κ → Matrix Y X ℂ) (Z : Matrix X X ℂ) :
    (MatrixMap.of_kraus K K) Z = ∑ l, K l * Z * (K l)ᴴ := by
  simp [MatrixMap.of_kraus]

lemma kraus_single_apply (K : κ → Matrix Y X ℂ) (c c' : X) (y y' : Y) :
    (MatrixMap.of_kraus K K) (Matrix.single c c' 1) y y' = ∑ l, K l y c * star (K l y' c') := by
  rw [of_kraus_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single c']
  · rw [Finset.sum_eq_single c]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · intro x _ hx
    rw [Finset.sum_eq_zero]
    · simp
    · intro z _
      simp [Ne.symm hx]
  · simp

/-- the Heisenberg-picture effect `∑ K† P K` -/
def effOf (P : Matrix Y Y ℂ) (K : κ → Matrix Y X ℂ) : Matrix X X ℂ := ∑ l, (K l)ᴴ * P * K l

lemma trace_one_kron_mul {A Z : Type} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]
    (P : Matrix Z Z ℂ) (W : Matrix (A × Z) (A × Z) ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ P) * W).trace = ∑ a, ∑ y, ∑ y2, P y y2 * W (a, y2) (a, y) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma id_eq_kraus (A : Type) [Fintype A] [DecidableEq A] :
    MatrixMap.id A ℂ = MatrixMap.of_kraus (fun _ : Unit => (1 : Matrix A A ℂ))
      (fun _ : Unit => (1 : Matrix A A ℂ)) := by
  apply LinearMap.ext
  intro Z
  rw [of_kraus_apply]
  simp [MatrixMap.id]

lemma trace_mul_single (M : Matrix X X ℂ) (x x' : X) :
    (M * Matrix.single x' x (1 : ℂ)).trace = M x x' := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp only [and_true, mul_ite, mul_one, mul_zero]
      rw [if_neg (fun h => hb h.symm)]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [Ne.symm hb]
  · simp

lemma dual_gen (d : ℕ) (P : Matrix Y Y ℂ) (K : κ → Matrix Y X ℂ)
    (Z : Matrix (Fin d × X) (Fin d × X) ℂ) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P) *
        (MatrixMap.id (Fin d) ℂ ⊗ₖₘ MatrixMap.of_kraus K K) Z).trace =
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ effOf P K) * Z).trace := by
  rw [id_eq_kraus, MatrixMap.kron_of_kraus, of_kraus_apply, Matrix.mul_sum, Matrix.trace_sum]
  have h : ∀ l : Unit × κ, (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ P) *
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K l.2) * Z *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K l.2)ᴴ)).trace =
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ ((K l.2)ᴴ * P * K l.2)) * Z).trace := by
    intro l
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  simp only [h]
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  congr 2
  rw [Fintype.sum_prod_type, Fintype.sum_unique, effOf]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

lemma kraus_tp (K : κ → Matrix Y X ℂ) (h : (MatrixMap.of_kraus K K).IsTracePreserving) :
    ∑ l, (K l)ᴴ * K l = 1 := by
  ext x x'
  have h1 := h (Matrix.single x' x (1 : ℂ))
  rw [of_kraus_apply, Matrix.trace_sum] at h1
  have h2 : ∀ l, (K l * Matrix.single x' x (1 : ℂ) * (K l)ᴴ).trace = ((K l)ᴴ * K l) x x' := by
    intro l
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_mul_single]
  simp only [h2] at h1
  rw [Matrix.sum_apply, h1, Matrix.one_apply]
  by_cases hxx : x = x'
  · subst hxx
    rw [Matrix.trace_single_eq_same, if_pos rfl]
  · rw [if_neg hxx]
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hxx (h2.trans h1.symm)

lemma effOf_psd (P : Matrix Y Y ℂ) (hP : P.PosSemidef) (K : κ → Matrix Y X ℂ) :
    (effOf P K).PosSemidef := by
  unfold effOf
  exact Matrix.posSemidef_sum _ (fun l _ => hP.conjTranspose_mul_mul_same (K l))

lemma effOf_le (P : Matrix Y Y ℂ) (hP : (1 - P).PosSemidef) (K : κ → Matrix Y X ℂ)
    (hK : ∑ l, (K l)ᴴ * K l = 1) : (1 - effOf P K).PosSemidef := by
  have h : 1 - effOf P K = ∑ l, (K l)ᴴ * (1 - P) * K l := by
    rw [← hK, effOf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun l _ => hP.conjTranspose_mul_mul_same (K l))

end Eff

section SqLe

variable {X : Type} [Fintype X] [DecidableEq X]

lemma psd_diag_nonneg (M : Matrix X X ℂ) (hM : M.PosSemidef) (i : X) : 0 ≤ (M i i).re := by
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i 1)
  have h2 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [h2] at h
  exact (Complex.nonneg_iff.mp h).1

lemma sq_le (E : Matrix X X ℂ) (h0 : E.PosSemidef) (h1 : (1 - E).PosSemidef) :
    (E - E * E).PosSemidef := by
  have hE := h0.1
  set U : Matrix X X ℂ := (hE.eigenvectorUnitary : Matrix X X ℂ) with hUdef
  set D : Matrix X X ℂ := Matrix.diagonal (fun i => ((hE.eigenvalues i : ℝ) : ℂ)) with hD
  have hspec : E = U * D * star U := spec hE
  have hU1 : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hE.eigenvectorUnitary
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hE.eigenvectorUnitary.2
  have hDle : (1 - D).PosSemidef := by
    have h := h1.conjTranspose_mul_mul_same U
    have : Uᴴ * (1 - E) * U = 1 - D := by
      rw [hspec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [show Uᴴ = star U from rfl, hU1]
      rw [show star U * (U * D * star U) * U = (star U * U) * D * (star U * U) by
        simp only [Matrix.mul_assoc], hU1, Matrix.one_mul, Matrix.mul_one]
    rwa [this] at h
  have hl : ∀ i, 0 ≤ hE.eigenvalues i ∧ hE.eigenvalues i ≤ 1 := by
    intro i
    refine ⟨h0.eigenvalues_nonneg i, ?_⟩
    have := psd_diag_nonneg _ hDle i
    simp only [hD, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
    linarith
  have hEE : E - E * E = U * (D - D * D) * star U := by
    rw [hspec]
    rw [show U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U by
      simp only [Matrix.mul_assoc], hU1, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  have hDD : (D - D * D).PosSemidef := by
    rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have := hl i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (by nlinarith)
  rw [hEE]
  have := hDD.conjTranspose_mul_mul_same (star U)
  rwa [show (star U)ᴴ = U from by rw [show (star U)ᴴ = star (star U) from rfl, star_star]] at this

end SqLe

section Lift

variable {n d : ℕ} {m : Fin n → ℕ}

/-- `b ↦ (b|_S, b|_{Sᶜ})` -/
def eS (S : Finset (Fin n)) :
    ((i : Fin n) → Fin (m i)) ≃ ((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∉ S}) → Fin (m i)) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun i => Fin (m i))

def iota (S : Finset (Fin n)) :
    (Fin d × ((i : Fin n) → Fin (m i))) ≃
      (Fin d × (((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∉ S}) → Fin (m i)))) :=
  Equiv.prodCongr (Equiv.refl _) (eS S)

/-- `I_A ⊗ F ⊗ I_{Sᶜ}` on the whole space -/
noncomputable def lift (S : Finset (Fin n))
    (F : Matrix ((i : {i // i ∈ S}) → Fin (m i)) ((i : {i // i ∈ S}) → Fin (m i)) ℂ) :
    Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ :=
  ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (F ⊗ₖ (1 : Matrix ((i : {i // i ∉ S}) → Fin (m i))
    ((i : {i // i ∉ S}) → Fin (m i)) ℂ))).submatrix (iota S) (iota S)

lemma lift_mul (S : Finset (Fin n)) (F G : Matrix ((i : {i // i ∈ S}) → Fin (m i))
    ((i : {i // i ∈ S}) → Fin (m i)) ℂ) :
    lift (d := d) S F * lift S G = lift S (F * G) := by
  unfold lift
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul]

lemma lift_conjTranspose (S : Finset (Fin n)) (F : Matrix ((i : {i // i ∈ S}) → Fin (m i))
    ((i : {i // i ∈ S}) → Fin (m i)) ℂ) :
    (lift (d := d) S F)ᴴ = lift S Fᴴ := by
  unfold lift
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one]

lemma lift_psd (S : Finset (Fin n)) (F : Matrix ((i : {i // i ∈ S}) → Fin (m i))
    ((i : {i // i ∈ S}) → Fin (m i)) ℂ) (hF : F.PosSemidef) :
    (lift (d := d) S F).PosSemidef := by
  unfold lift
  exact (Matrix.PosSemidef.one.kronecker (hF.kronecker Matrix.PosSemidef.one)).submatrix _

lemma lift_sub (S : Finset (Fin n)) (F G : Matrix ((i : {i // i ∈ S}) → Fin (m i))
    ((i : {i // i ∈ S}) → Fin (m i)) ℂ) :
    lift (d := d) S F - lift S G = lift S (F - G) := by
  unfold lift
  ext p q
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  ring

lemma trace_submatrix_equiv' {α β : Type} [Fintype α] [Fintype β] (A : Matrix β β ℂ) (e : α ≃ β) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => A j j)

lemma trace_mul_sub_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix β β ℂ) (Z : Matrix α α ℂ) (e : α ≃ β) :
    (A.submatrix e e * Z).trace = (A * Z.submatrix e.symm e.symm).trace := by
  have : Z = (Z.submatrix e.symm e.symm).submatrix e e := by
    ext i j
    simp
  rw [this, Matrix.submatrix_mul_equiv, trace_submatrix_equiv']
  simp

lemma trace_lift (S : Finset (Fin n)) (F : Matrix ((i : {i // i ∈ S}) → Fin (m i))
    ((i : {i // i ∈ S}) → Fin (m i)) ℂ)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ) :
    (lift S F * σ).trace = (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ F) * marginal S σ).trace := by
  unfold lift
  rw [trace_mul_sub_equiv, trace_one_kron_mul, trace_one_kron_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, marginal, Finset.mul_sum, Matrix.submatrix_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  rfl

end Lift

section Lift2

variable {n d : ℕ} {m : Fin n → ℕ}

/-- `G ⊗ I` on the configurations off `S` (for `T` disjoint from `S`) -/
noncomputable def liftC (S T : Finset (Fin n)) (hST : Disjoint S T)
    (G : Matrix ((i : {i // i ∈ T}) → Fin (m i)) ((i : {i // i ∈ T}) → Fin (m i)) ℂ) :
    Matrix ((i : {i // i ∉ S}) → Fin (m i)) ((i : {i // i ∉ S}) → Fin (m i)) ℂ :=
  (G ⊗ₖ (1 : Matrix ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i))
    ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i)) ℂ)).submatrix (splitT S T hST).symm
      (splitT S T hST).symm

lemma liftT_eq (S T : Finset (Fin n)) (hST : Disjoint S T)
    (G : Matrix ((i : {i // i ∈ T}) → Fin (m i)) ((i : {i // i ∈ T}) → Fin (m i)) ℂ) :
    lift (d := d) T G = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
      ((1 : Matrix ((i : {i // i ∈ S}) → Fin (m i)) ((i : {i // i ∈ S}) → Fin (m i)) ℂ) ⊗ₖ
        liftC S T hST G)).submatrix (iota S) (iota S) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hc : ((fun i : {i // i ∉ T} => b i.1) = (fun i : {i // i ∉ T} => b' i.1)) ↔
      ((fun i : {i // i ∈ S} => b i.1) = (fun i : {i // i ∈ S} => b' i.1) ∧
        (fun i : {i // i ∉ S ∧ i ∉ T} => b i.1) = (fun i : {i // i ∉ S ∧ i ∉ T} => b' i.1)) := by
    constructor
    · intro h
      constructor
      · funext i
        exact congrFun h ⟨i.1, fun hT => Finset.disjoint_left.mp hST i.2 hT⟩
      · funext i
        exact congrFun h ⟨i.1, i.2.2⟩
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hS : i.1 ∈ S
      · exact congrFun h1 ⟨i.1, hS⟩
      · exact congrFun h2 ⟨i.1, hS, i.2⟩
  simp only [lift, liftC, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, iota, eS,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, Matrix.one_apply]
  show (if a = a' then (1 : ℂ) else 0) * (G (fun i : {i // i ∈ T} => b i.1) (fun i : {i // i ∈ T} => b' i.1) *
      (if (fun i : {i // i ∉ T} => b i.1) = (fun i : {i // i ∉ T} => b' i.1) then 1 else 0)) =
    (if a = a' then (1 : ℂ) else 0) * ((if (fun i : {i // i ∈ S} => b i.1) = (fun i : {i // i ∈ S} => b' i.1)
      then 1 else 0) * (G (fun i : {i // i ∈ T} => b i.1) (fun i : {i // i ∈ T} => b' i.1) *
        (if (fun i : {i // i ∉ S ∧ i ∉ T} => b i.1) = (fun i : {i // i ∉ S ∧ i ∉ T} => b' i.1) then 1 else 0)))
  by_cases h : (fun i : {i // i ∉ T} => b i.1) = (fun i : {i // i ∉ T} => b' i.1)
  · rw [if_pos h, if_pos (hc.mp h).1, if_pos (hc.mp h).2]
    ring
  · rw [if_neg h]
    by_cases h1 : (fun i : {i // i ∈ S} => b i.1) = (fun i : {i // i ∈ S} => b' i.1)
    · rw [if_pos h1, if_neg (fun h2 => h (hc.mpr ⟨h1, h2⟩))]
      ring
    · rw [if_neg h1]
      ring

lemma trace_lift2 (S T : Finset (Fin n)) (hST : Disjoint S T)
    (F : Matrix ((i : {i // i ∈ S}) → Fin (m i)) ((i : {i // i ∈ S}) → Fin (m i)) ℂ)
    (G : Matrix ((i : {i // i ∈ T}) → Fin (m i)) ((i : {i // i ∈ T}) → Fin (m i)) ℂ)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ) :
    (lift S F * lift T G * σ).trace =
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (F ⊗ₖ G)) * marginal₂ S T σ).trace := by
  rw [liftT_eq S T hST G]
  unfold lift
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  rw [trace_mul_sub_equiv, trace_one_kron_mul, trace_one_kron_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, liftC,
    marginal₂, Finset.mul_sum]
  -- reindex the configurations off `S`
  have hre : ∀ (x x' : (i : {i // i ∈ S}) → Fin (m i)),
      ∑ y : (i : {i // i ∉ S}) → Fin (m i), ∑ y' : (i : {i // i ∉ S}) → Fin (m i),
        F x x' * (G ((splitT S T hST).symm y).1 ((splitT S T hST).symm y').1 *
          (1 : Matrix ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i))
            ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i)) ℂ) ((splitT S T hST).symm y).2
              ((splitT S T hST).symm y').2) *
          σ ((iota S).symm (a, x', y')) ((iota S).symm (a, x, y)) =
      ∑ t : (i : {i // i ∈ T}) → Fin (m i), ∑ z : (i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i),
        ∑ t' : (i : {i // i ∈ T}) → Fin (m i),
          F x x' * G t t' * σ (a, glue₂ S T x' t' z) (a, glue₂ S T x t z) := by
    intro x x'
    rw [← Fintype.sum_equiv (splitT S T hST) _ _ (fun p => rfl)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun z _ => ?_))
    rw [← Fintype.sum_equiv (splitT S T hST) _ _ (fun p => rfl)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun t' _ => ?_)
    have e1 : ∀ p, (splitT (m := m) S T hST).symm ((splitT (m := m) S T hST) p) = p := fun p =>
      Equiv.symm_apply_apply _ p
    simp only [e1, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    show F x x' * G t t' * σ (a, glue S x' (splitT S T hST (t', z)))
        (a, glue S x (splitT S T hST (t, z))) = _
    rw [glue_splitT, glue_splitT]
  have hL : ∀ (f : ((i : {i // i ∈ S}) → Fin (m i)) → ((i : {i // i ∉ S}) → Fin (m i)) →
      ((i : {i // i ∈ S}) → Fin (m i)) → ((i : {i // i ∉ S}) → Fin (m i)) → ℂ),
      ∑ x, ∑ y, ∑ x', ∑ y', f x y x' y' = ∑ x, ∑ x', ∑ y, ∑ y', f x y x' y' := by
    intro f
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
  rw [hL]
  simp only [hre]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun t _ => ?_))
  rw [Finset.sum_comm]

end Lift2

section Ops

variable (d : ℕ)

/-- the `C`-diagonal of `projC` -/
def cC : (Fin d ⊕ Unit) → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)

lemma projC_eq : projC d = Matrix.diagonal (cC d) := rfl

lemma cC_sq (s : Fin d ⊕ Unit) : cC d s * cC d s = cC d s := by
  rcases s with c | u <;> simp [cC]

/-- the maximally entangled vector `|φ⟩ = d^{-1/2} ∑_a |a⟩|a⟩` on `A ⊗ C ⊆ A ⊗ D` -/
noncomputable def phiv : (Fin d × (Fin d ⊕ Unit)) → ℂ :=
  fun x => if x.2 = Sum.inl x.1 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0

noncomputable def Phi : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ :=
  vecMulVec (phiv d) (star (phiv d))

noncomputable def Pc : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ projC d

lemma Phi_apply (hd : 1 ≤ d) (a a' : Fin d) (s s' : Fin d ⊕ Unit) :
    Phi d (a, s) (a', s') = if s = Sum.inl a ∧ s' = Sum.inl a' then ((d : ℂ))⁻¹ else 0 := by
  simp only [Phi, vecMulVec_apply, phiv, Pi.star_apply]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = ((d : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd'.le]
    push_cast
    rfl
  have hsq' : ((Real.sqrt d : ℂ))⁻¹ * ((Real.sqrt d : ℂ))⁻¹ = ((d : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd'.le]
    push_cast
    rfl
  by_cases h1 : s = Sum.inl a <;> by_cases h2 : s' = Sum.inl a' <;> simp [h1, h2, hsq, hsq']

lemma phiv_norm (hd : 1 ≤ d) : star (phiv d) ⬝ᵥ phiv d = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [dotProduct, Pi.star_apply, phiv, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Sum.inl.injEq, reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero, add_zero]
  have h : ∀ a : Fin d, ∑ c : Fin d, (star (if c = a then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0)) *
      (if c = a then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0) = ((d : ℂ))⁻¹ := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd'.le]
      push_cast
      rfl
    · intro c _ hc
      simp [hc]
    · simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma Phi_herm : (Phi d)ᴴ = Phi d := by
  simp only [Phi]
  rw [Matrix.conjTranspose_vecMulVec, star_star]

lemma Phi_idem (hd : 1 ≤ d) : Phi d * Phi d = Phi d := by
  simp only [Phi]
  rw [Matrix.vecMulVec_mul_vecMulVec, phiv_norm d hd, one_smul]

lemma Pc_herm : (Pc d)ᴴ = Pc d := by
  simp only [Pc]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, projC_eq,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext s
  rcases s with c | u <;> simp [cC]

lemma Pc_idem : Pc d * Pc d = Pc d := by
  simp only [Pc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, projC_eq, diagonal_mul_diagonal]
  congr 2
  funext s
  exact cC_sq d s

lemma Pc_Phi (hd : 1 ≤ d) : Pc d * Phi d = Phi d := by
  ext ⟨a, s⟩ ⟨a', s'⟩
  simp only [Pc, Matrix.mul_apply, kroneckerMap_apply, projC_eq, Matrix.one_apply,
    Matrix.diagonal_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single s]
    · simp only [if_true, one_mul]
      rw [Phi_apply d hd]
      rcases s with c | u
      · simp [cC]
      · simp [cC]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro t _
    simp [Ne.symm hb]
  · simp

lemma Phi_Pc (hd : 1 ≤ d) : Phi d * Pc d = Phi d := by
  have h := congrArg Matrix.conjTranspose (Pc_Phi d hd)
  rw [Matrix.conjTranspose_mul, Phi_herm, Pc_herm] at h
  exact h

/-- `M_S = I ⊗ Π_C − Φ` -/
noncomputable def MS : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ := Pc d - Phi d

lemma MS_herm : (MS d)ᴴ = MS d := by
  simp only [MS]
  rw [Matrix.conjTranspose_sub, Pc_herm, Phi_herm]

lemma MS_idem (hd : 1 ≤ d) : MS d * MS d = MS d := by
  simp only [MS]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Pc_idem, Pc_Phi d hd, Phi_Pc d hd,
    Phi_idem d hd]
  abel

lemma MS_psd (hd : 1 ≤ d) : (MS d).PosSemidef := proj_psd _ (MS_herm d) (MS_idem d hd)

lemma MS_compl_psd (hd : 1 ≤ d) : (1 - MS d).PosSemidef :=
  proj_compl_psd _ (MS_herm d) (MS_idem d hd)

end Ops

section Rho

variable (d : ℕ)

lemma rho_ll (lam : ℝ) (a a' c c' : Fin d) :
    rhoLam d lam (a, Sum.inl c) (a', Sum.inl c') = if a = c ∧ a' = c' then (lam : ℂ) / d else 0 :=
  rfl

lemma rho_rr (lam : ℝ) (a a' : Fin d) (u u' : Unit) :
    rhoLam d lam (a, Sum.inr u) (a', Sum.inr u') = if a = a' then ((1 - lam : ℝ) : ℂ) / d else 0 :=
  rfl

lemma rho_lr (lam : ℝ) (a a' c : Fin d) (u : Unit) :
    rhoLam d lam (a, Sum.inl c) (a', Sum.inr u) = 0 := rfl

lemma rho_rl (lam : ℝ) (a a' c : Fin d) (u : Unit) :
    rhoLam d lam (a, Sum.inr u) (a', Sum.inl c) = 0 := rfl

lemma rho_herm (lam : ℝ) : (rhoLam d lam).IsHermitian := by
  ext ⟨a, s⟩ ⟨a', s'⟩
  rw [Matrix.conjTranspose_apply]
  rcases s with c | u <;> rcases s' with c' | u'
  · rw [rho_ll, rho_ll]
    by_cases h : a' = c' ∧ a = c
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      simp [Complex.conj_ofReal]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
      simp
  · rw [rho_lr, rho_rl]
    simp
  · rw [rho_rl, rho_lr]
    simp
  · rw [rho_rr, rho_rr]
    by_cases h : a' = a
    · rw [if_pos h, if_pos h.symm]
      simp [Complex.conj_ofReal]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      simp

lemma rho_trace (hd : 1 ≤ d) (lam : ℝ) : (rhoLam d lam).trace = 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_unique]
  simp only [rho_ll, rho_rr, and_self, if_true]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  ring

lemma trace_MS_rho (hd : 1 ≤ d) (lam : ℝ) : (MS d * rhoLam d lam).trace = 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : (Pc d * rhoLam d lam).trace = lam := by
    simp only [Pc, Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, projC_eq,
      Matrix.one_apply, Matrix.diagonal_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fintype.sum_unique]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, reduceCtorEq, if_false, Sum.inl.injEq,
      Finset.sum_const_zero, add_zero, zero_add, cC, Sum.elim_inl, Sum.elim_inr]
    simp only [rho_ll, and_self, if_true, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h2 : (Phi d * rhoLam d lam).trace = lam := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fintype.sum_unique, Phi_apply d hd]
    simp only [Sum.inl.injEq, reduceCtorEq, false_and, and_false, if_false, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    have h3 : ∀ a : Fin d, ∑ c : Fin d, ∑ a' : Fin d, ∑ c' : Fin d,
        (if c = a ∧ c' = a' then ((d : ℂ))⁻¹ else 0) * rhoLam d lam (a', Sum.inl c') (a, Sum.inl c) =
          ∑ a' : Fin d, ((d : ℂ))⁻¹ * ((lam : ℂ) / d) := by
      intro a
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl (fun a' _ => ?_)
        rw [Finset.sum_eq_single a']
        · simp [rho_ll]
        · intro c' _ hc'
          simp [hc']
        · simp
      · intro c _ hc
        apply Finset.sum_eq_zero
        intro a' _
        apply Finset.sum_eq_zero
        intro c' _
        simp [hc]
      · simp
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [MS, Matrix.sub_mul, Matrix.trace_sub, h1, h2, sub_self]

end Rho

section Vecs

variable {I : Type} [Fintype I]

noncomputable def vecE (e : I ≃ Fin (Fintype.card I)) (f : I → ℂ) :
    EuclideanSpace ℂ (Fin (Fintype.card I)) :=
  WithLp.toLp 2 (fun j => f (e.symm j))

lemma inner_vecE (e : I ≃ Fin (Fintype.card I)) (f g : I → ℂ) :
    inner ℂ (vecE e f) (vecE e g) = ∑ i, star (f i) * g i := by
  simp only [vecE, PiLp.inner_apply, RCLike.inner_apply', PiLp.toLp_apply]
  exact Equiv.sum_comp e.symm (fun i => star (f i) * g i)

lemma norm_sq_vecE (e : I ≃ Fin (Fintype.card I)) (f : I → ℂ) :
    ‖vecE e f‖ ^ 2 = (∑ i, star (f i) * f i).re := by
  rw [@norm_sq_eq_re_inner ℂ, inner_vecE]
  rfl

end Vecs

section Misc

variable (d : ℕ)

lemma projC_herm : (projC d)ᴴ = projC d := by
  unfold projC
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  cases s <;> simp

lemma projC_idem : projC d * projC d = projC d := by
  unfold projC
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  cases s <;> simp

lemma trace_projC_rho (hd : 1 ≤ d) (lam : ℝ) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ projC d) * rhoLam d lam).trace = (lam : ℂ) := by
  rw [trace_one_kron_mul]
  have h1 : ∀ a : Fin d, ∀ y : Fin d ⊕ Unit, ∑ y2, projC d y y2 * rhoLam d lam (a, y2) (a, y) =
      projC d y y * rhoLam d lam (a, y) (a, y) := by
    intro a y
    rw [Finset.sum_eq_single y]
    · intro b _ hb
      simp [projC, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    · simp
  simp only [h1]
  have h2 : ∀ a : Fin d, ∑ y : Fin d ⊕ Unit, projC d y y * rhoLam d lam (a, y) (a, y) =
      (lam : ℂ) / d := by
    intro a
    rw [Fintype.sum_sum_type]
    simp only [projC, Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a]
    · simp [rhoLam]
    · intro c _ hc
      simp [rhoLam, Ne.symm hc]
    · simp
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp

end Misc

section Value

variable {V : Type} [Fintype V] [DecidableEq V] {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}

lemma value_mem (G : SimpleGraph V) (μ : ℝ) (W : Matrix H (Fin r) ℂ) (hW : (W * Wᴴ).trace = 1)
    (Et : V → Matrix H H ℂ) (hEt : ∀ v, (Et v)ᴴ = Et v) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (p : V → ℝ) (hp : ∀ v, 0 < p v)
    (hpdef : ∀ v, (Et v * Et v * (W * Wᴴ)).trace + (c v : ℂ) = (p v : ℂ))
    (hψ : ∀ v, (Et v * (W * Wᴴ)).trace = (p v : ℂ))
    (hadj : ∀ v w, G.Adj v w →
      ‖(Et v * Et w * (W * Wᴴ)).trace‖ ≤ μ * Real.sqrt (p v) * Real.sqrt (p w)) :
    ∑ v, p v ∈ thetaValues G μ := by
  classical
  let I := (H × Fin r) ⊕ V
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let f : V → I → ℂ := fun v => Sum.elim (fun q => (Et v * W) q.1 q.2)
    (fun w => if w = v then ((Real.sqrt (c v) : ℝ) : ℂ) else 0)
  let g : I → ℂ := Sum.elim (fun q => W q.1 q.2) (fun _ => 0)
  -- inner products
  have htr1 : ∀ v w, ∑ q : H × Fin r, star ((Et v * W) q.1 q.2) * (Et w * W) q.1 q.2 =
      (Et v * Et w * (W * Wᴴ)).trace := by
    intro v w
    have : ((Et v * W)ᴴ * (Et w * W)).trace = (Et v * Et w * (W * Wᴴ)).trace := by
      rw [Matrix.conjTranspose_mul, hEt v, ← Matrix.mul_assoc (Et v * Et w) W Wᴴ,
        Matrix.trace_mul_comm (Et v * Et w * W) Wᴴ]
      simp only [Matrix.mul_assoc]
    rw [← this]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hff : ∀ v w, ∑ i, star (f v i) * f w i =
      (Et v * Et w * (W * Wᴴ)).trace + (if v = w then (c v : ℂ) else 0) := by
    intro v w
    rw [Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr]
    rw [htr1]
    congr 1
    by_cases hvw : v = w
    · subst hvw
      rw [if_pos rfl, Finset.sum_eq_single v]
      · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc v)]
      · intro b _ hb
        simp [hb]
      · simp
    · rw [if_neg hvw]
      apply Finset.sum_eq_zero
      intro b _
      by_cases h1 : b = v
      · subst h1
        simp [Ne.symm hvw, hvw]
      · simp [h1]
  have hgf : ∀ v, ∑ i, star (g i) * f v i = (p v : ℂ) := by
    intro v
    rw [Fintype.sum_sum_type]
    simp only [g, f, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [← hψ v]
    have : (Et v * (W * Wᴴ)).trace = (Wᴴ * (Et v * W)).trace := by
      rw [Matrix.trace_mul_comm Wᴴ, show Et v * W * Wᴴ = Et v * (W * Wᴴ) by
        simp only [Matrix.mul_assoc]]
    rw [this]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hgg : ∑ i, star (g i) * g i = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [g, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [← hW]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hnorm : ∀ v, ‖vecE e (f v)‖ = Real.sqrt (p v) := by
    intro v
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vecE, hff v v, if_pos rfl, hpdef v,
      Complex.ofReal_re]
  have hnψ : ‖vecE e g‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vecE, hgg, Complex.one_re, Real.sqrt_one]
  let u : V → EuclideanSpace ℂ (Fin (Fintype.card I)) :=
    fun v => (((Real.sqrt (p v))⁻¹ : ℝ) : ℂ) • vecE e (f v)
  have hsq : ∀ v, 0 < Real.sqrt (p v) := fun v => Real.sqrt_pos.mpr (hp v)
  refine ⟨Fintype.card I, u, vecE e g, ⟨fun v => ?_, fun v w hvw => ?_⟩, hnψ, ?_⟩
  · simp only [u]
    rw [norm_smul, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsq v)),
      inv_mul_cancel₀ (hsq v).ne']
  · simp only [u]
    rw [inner_smul_left, inner_smul_right, inner_vecE, hff, if_neg (G.ne_of_adj hvw), add_zero,
      Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsq v)),
      abs_of_pos (inv_pos.mpr (hsq w))]
    have h := hadj v w hvw
    have h1 := hsq v
    have h2 := hsq w
    calc (Real.sqrt (p v))⁻¹ * ((Real.sqrt (p w))⁻¹ * ‖(Et v * Et w * (W * Wᴴ)).trace‖)
        ≤ (Real.sqrt (p v))⁻¹ * ((Real.sqrt (p w))⁻¹ *
            (μ * Real.sqrt (p v) * Real.sqrt (p w))) := by
          apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr h1).le
          exact mul_le_mul_of_nonneg_left h (inv_pos.mpr h2).le
      _ = μ := by
          field_simp
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [u]
    rw [inner_smul_right, inner_vecE, hgf, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsq v)),
      abs_of_pos (hp v), mul_pow, inv_pow, Real.sq_sqrt (hp v).le]
    field_simp

end Value

section Helpers

lemma theta_bdd {V : Type} [Fintype V] (G : SimpleGraph V) (μ : ℝ) :
    BddAbove (thetaValues G μ) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro t ⟨m, v, ψ, hv, hψ, rfl⟩
  calc ∑ i, ‖inner ℂ ψ (v i)‖ ^ 2 ≤ ∑ _i : V, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h := norm_inner_le_norm (𝕜 := ℂ) ψ (v i)
        rw [hψ, hv.1 i, mul_one] at h
        have h0 := norm_nonneg (inner ℂ ψ (v i))
        nlinarith
    _ = Fintype.card V := by simp

lemma trace_herm_real {n : Type} [Fintype n] (A B : Matrix n n ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hB, Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith

variable {n d : ℕ} {m : Fin n → ℕ}

lemma lift_mul_liftT (S T : Finset (Fin n)) (hST : Disjoint S T)
    (F : Matrix ((i : {i // i ∈ S}) → Fin (m i)) ((i : {i // i ∈ S}) → Fin (m i)) ℂ)
    (G : Matrix ((i : {i // i ∈ T}) → Fin (m i)) ((i : {i // i ∈ T}) → Fin (m i)) ℂ) :
    lift (d := d) S F * lift T G = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
      (F ⊗ₖ liftC S T hST G)).submatrix (iota S) (iota S) := by
  rw [liftT_eq S T hST G]
  unfold lift
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

lemma liftC_psd (S T : Finset (Fin n)) (hST : Disjoint S T)
    (G : Matrix ((i : {i // i ∈ T}) → Fin (m i)) ((i : {i // i ∈ T}) → Fin (m i)) ℂ)
    (hG : G.PosSemidef) : (liftC S T hST G).PosSemidef := by
  unfold liftC
  exact (hG.kronecker Matrix.PosSemidef.one).submatrix _

lemma effOf_kron {X Y X' Y' κ κ' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [Fintype κ] [Fintype κ']
    (P : Matrix Y Y ℂ) (P' : Matrix Y' Y' ℂ) (K : κ → Matrix Y X ℂ) (K' : κ' → Matrix Y' X' ℂ) :
    effOf (P ⊗ₖ P') (fun l : κ × κ' => K l.1 ⊗ₖ K' l.2) = effOf P K ⊗ₖ effOf P' K' := by
  unfold effOf
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [Fintype.sum_prod_type]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]

end Helpers

section Main

theorem main17 (n k d : ℕ) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (hd : 2 ≤ d)
    (m : Fin n → ℕ)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : IsState σ) (lam ε : ℝ) (hε : 0 ≤ ε) (hεlam : ε < lam) (hlam : lam ≤ 1)
    (R : ∀ S : Finset (Fin n), MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (hR : ∀ S : Finset (Fin n), S.card = k → IsChannel (R S))
    (hclose : ∀ S : Finset (Fin n), S.card = k →
      traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ R S) (marginal S σ)) (rhoLam d lam) ≤ ε) :
    lam ≤ (k : ℝ) / n +
      ε * (1 + 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) * (((n : ℝ) - k) / n)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hle : 0 < lam - ε := by linarith
  have h1d : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  set μ := 2 * ε / ((1 - 1 / (d : ℝ)) * (lam - ε)) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hnpos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
  have hRHS : (k : ℝ) / n + ε * (1 + 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) *
      (((n : ℝ) - k) / n)) = (k : ℝ) / n + ε + μ * (((n : ℝ) - k) / n) := by
    rw [hμ]
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hd1' : (d : ℝ) - 1 ≠ 0 := by linarith
    have hl0 : lam - ε ≠ 0 := hle.ne'
    field_simp
    ring
  rw [hRHS]
  by_cases hμ1 : 1 < μ
  · have h1 : ((n : ℝ) - k) / n ≤ μ * (((n : ℝ) - k) / n) := by
      have : 0 ≤ ((n : ℝ) - k) / n := div_nonneg (by linarith) hnpos.le
      nlinarith
    have h2 : (k : ℝ) / n + ((n : ℝ) - k) / n = 1 := by
      field_simp
      ring
    linarith
  push Not at hμ1
  let Kset := {S : Finset (Fin n) // S.card = k}
  have hK : ∀ S : Kset, ∃ M : ((Fin d ⊕ Unit) × ((i : {i // i ∈ S.1}) → Fin (m i))) →
      Matrix (Fin d ⊕ Unit) ((i : {i // i ∈ S.1}) → Fin (m i)) ℂ,
      R S.1 = MatrixMap.of_kraus M M :=
    fun S => MatrixMap.IsCompletelyPositive.exists_kraus (R S.1) (hR S.1 S.2).1
  choose M hM using hK
  let E : ∀ S : Kset, Matrix ((i : {i // i ∈ S.1}) → Fin (m i))
      ((i : {i // i ∈ S.1}) → Fin (m i)) ℂ := fun S => effOf (projC d) (M S)
  have hPipsd : (projC d).PosSemidef := proj_psd _ (projC_herm d) (projC_idem d)
  have hPic : (1 - projC d).PosSemidef := proj_compl_psd _ (projC_herm d) (projC_idem d)
  have hEpsd : ∀ S, (E S).PosSemidef := fun S => effOf_psd _ hPipsd _
  have hTP : ∀ S : Kset, ∑ l, (M S l)ᴴ * M S l = 1 :=
    fun S => kraus_tp _ (by rw [← hM S]; exact (hR S.1 S.2).2)
  have hEle : ∀ S, (1 - E S).PosSemidef := fun S => effOf_le _ hPic _ (hTP S)
  let Et : Kset → Matrix (Fin d × ((i : Fin n) → Fin (m i)))
      (Fin d × ((i : Fin n) → Fin (m i))) ℂ := fun S => lift S.1 (E S)
  have hEt : ∀ S, (Et S)ᴴ = Et S := by
    intro S
    simp only [Et]
    rw [lift_conjTranspose, (hEpsd S).1.eq]
  have hσH : σᴴ = σ := hσ.1.1
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hσ.1
  let W : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin r) ℂ := Matrix.of fun h j => v j h
  have hWσ : W * Wᴴ = σ := by
    ext h h'
    rw [hv]
    simp [W, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  let p : Kset → ℝ := fun S => (Et S * σ).trace.re
  have hpR : ∀ S, ((p S : ℝ) : ℂ) = (Et S * σ).trace := fun S => trace_herm_real _ _ (hEt S) hσH
  have hp_eq : ∀ S : Kset, (Et S * σ).trace = (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ projC d) *
      (MatrixMap.id (Fin d) ℂ ⊗ₖₘ R S.1) (marginal S.1 σ)).trace := by
    intro S
    simp only [Et]
    rw [trace_lift, hM S, dual_gen]
  have hp_ge : ∀ S : Kset, lam - ε ≤ p S := by
    intro S
    have hRS : IsChannel (R S.1) := hR S.1 S.2
    set ω := (MatrixMap.id (Fin d) ℂ ⊗ₖₘ R S.1) (marginal S.1 σ) with hω
    have hCP : (MatrixMap.id (Fin d) ℂ ⊗ₖₘ R S.1).IsCompletelyPositive :=
      MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hRS.1
    have hmS := marg_psd S.1 σ hσ.1
    have hωpsd : ω.PosSemidef := hCP.IsPositive hmS
    have hωtr : ω.trace = 1 := by
      rw [hω, (MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hRS.2)
        (marginal S.1 σ), marg_trace, hσ.2]
    set P := ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ projC d) with hP
    have hPpsd : P.PosSemidef := Matrix.PosSemidef.one.kronecker hPipsd
    have hP1 : (1 - P).PosSemidef := by
      have h1P : (1 : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ) - P =
          (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 - projC d) := by
        rw [hP, ← Matrix.one_kronecker_one]
        ext x y
        simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
        ring
      rw [h1P]
      exact Matrix.PosSemidef.one.kronecker hPic
    have hvar := variational ω (rhoLam d lam) (1 - P) hωpsd.1 (rho_herm d lam)
      (by rw [hωtr, rho_trace d hd1]) hP1 (by rw [sub_sub_cancel]; exact hPpsd)
    have hcl := hclose S.1 S.2
    have hexp : ((1 - P) * (ω - rhoLam d lam)).trace =
        (P * rhoLam d lam).trace - (P * ω).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_sub,
        Matrix.trace_sub, hωtr, rho_trace d hd1]
      ring
    rw [hexp, trace_projC_rho d hd1 lam, ← hp_eq S, ← hpR S] at hvar
    simp only [Complex.sub_re, Complex.ofReal_re] at hvar
    linarith
  have hppos : ∀ S, 0 < p S := fun S => by linarith [hp_ge S]
  let c : Kset → ℝ := fun S => ((Et S - Et S * Et S) * σ).trace.re
  have hEE : ∀ S, Et S - Et S * Et S = lift S.1 (E S - E S * E S) := by
    intro S
    simp only [Et]
    rw [lift_mul, lift_sub]
  have hc0 : ∀ S, 0 ≤ c S := by
    intro S
    simp only [c]
    rw [hEE S]
    exact trace_mul_psd_nonneg _ _ (lift_psd _ _ (sq_le _ (hEpsd S) (hEle S))) hσ.1
  have hcR : ∀ S, ((c S : ℝ) : ℂ) = ((Et S - Et S * Et S) * σ).trace := by
    intro S
    exact trace_herm_real _ _ (by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hEt S])
      hσH
  have hval : ∑ S, p S ∈ thetaValues (kneser n k) μ := by
    apply value_mem (kneser n k) μ W (by rw [hWσ, hσ.2]) Et hEt c hc0 p hppos
    · intro S
      rw [hWσ, hcR S, hpR S, Matrix.sub_mul, Matrix.trace_sub]
      ring
    · intro S
      rw [hWσ, hpR S]
    · intro S T hST
      rw [hWσ]
      have hdisj : Disjoint S.1 T.1 := by
        have := hST
        simp only [kneser, SimpleGraph.fromRel_adj] at this
        rcases this.2 with h | h
        · exact h
        · exact h.symm
      have hprod := lift_mul_liftT (d := d) S.1 T.1 hdisj (E S) (E T)
      have hprodpsd : (Et S * Et T).PosSemidef := by
        simp only [Et]
        rw [hprod]
        exact (Matrix.PosSemidef.one.kronecker ((hEpsd S).kronecker
          (liftC_psd _ _ hdisj _ (hEpsd T)))).submatrix _
      have hrR := trace_herm_real _ _ hprodpsd.1.eq hσH
      have hr0 := trace_mul_psd_nonneg _ _ hprodpsd hσ.1
      have hrbound : (Et S * Et T * σ).trace.re ≤ 2 * ε / (1 - 1 / (d : ℝ)) := by
        have happ := appendix_A_rST n d hd m σ hσ S.1 T.1 hdisj lam lam ε
          ⟨by linarith, hlam⟩ ⟨by linarith, hlam⟩ hε (R S.1) (R T.1) (hR S.1 S.2) (hR T.1 T.2)
          (hclose S.1 S.2) (hclose T.1 T.2)
        have heq : (Et S * Et T * σ).trace = (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
            (projC d ⊗ₖ projC d)) * (MatrixMap.id (Fin d) ℂ ⊗ₖₘ (R S.1 ⊗ₖₘ R T.1))
              (marginal₂ S.1 T.1 σ)).trace := by
          simp only [Et]
          rw [trace_lift2 S.1 T.1 hdisj, hM S, hM T, MatrixMap.kron_of_kraus, dual_gen, effOf_kron]
        rw [heq]
        exact happ
      rw [← hrR, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      have hsq : lam - ε ≤ Real.sqrt (p S) * Real.sqrt (p T) := by
        rw [← Real.sqrt_mul (hppos S).le]
        calc lam - ε = Real.sqrt ((lam - ε) * (lam - ε)) := (Real.sqrt_mul_self hle.le).symm
          _ ≤ Real.sqrt (p S * p T) :=
            Real.sqrt_le_sqrt (mul_le_mul (hp_ge S) (hp_ge T) hle.le (hppos S).le)
      have hμeq : 2 * ε / (1 - 1 / (d : ℝ)) = μ * (lam - ε) := by
        rw [hμ]
        field_simp
      calc (Et S * Et T * σ).trace.re ≤ μ * (lam - ε) := hrbound.trans (le_of_eq hμeq)
        _ ≤ μ * (Real.sqrt (p S) * Real.sqrt (p T)) := mul_le_mul_of_nonneg_left hsq hμ0
        _ = μ * Real.sqrt (p S) * Real.sqrt (p T) := by ring
  have hsum := le_csSup (theta_bdd (kneser n k) μ) hval
  have hcor := corollary_16 n k hk hkn μ hμ0 hμ1
  have hlow : (n.choose k : ℝ) * (lam - ε) ≤ ∑ S, p S := by
    have h1 : ∑ _S : Kset, (lam - ε) ≤ ∑ S, p S := Finset.sum_le_sum (fun S _ => hp_ge S)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : Fintype.card Kset = n.choose k := by
      simp only [Kset]
      rw [Fintype.card_finset_len, Fintype.card_fin]
    rwa [h2] at h1
  have hchoose : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = k * (n.choose k : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk] at h
    rw [mul_comm (k : ℝ)]
    exact_mod_cast h
  have hCpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have key : (n.choose k : ℝ) * (lam - ε) ≤
      ((n - 1).choose (k - 1) : ℝ) * (1 + μ * (((n : ℝ) - k) / k)) :=
    hlow.trans (hsum.trans hcor)
  have hratio : ((n - 1).choose (k - 1) : ℝ) = (k / n) * (n.choose k) := by
    field_simp
    linarith
  rw [hratio] at key
  have key2 : lam - ε ≤ (k / n) * (1 + μ * (((n : ℝ) - k) / k)) := by
    have : (n.choose k : ℝ) * (lam - ε) ≤ (n.choose k : ℝ) * ((k / n) *
        (1 + μ * (((n : ℝ) - k) / k))) := by
      calc (n.choose k : ℝ) * (lam - ε) ≤ (k / n) * (n.choose k) *
            (1 + μ * (((n : ℝ) - k) / k)) := key
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hCpos
  have hexp2 : (k / n : ℝ) * (1 + μ * (((n : ℝ) - k) / k)) = k / n + μ * (((n : ℝ) - k) / n) := by
    field_simp
  rw [hexp2] at key2
  linarith

end Main


section Choi

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma choiState_apply (N : MatrixMap A B ℂ) (a a' : A) (b b' : B) :
    choiState N (a, b) (a', b') = (1 / (Fintype.card A : ℂ)) * N (Matrix.single a a' 1) b b' := by
  unfold choiState
  rw [kron_id_left_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a']
    · simp [maxEnt, mul_comm]
    · intro c _ hc
      simp [maxEnt, Ne.symm hc]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro c' _
    simp [maxEnt, Ne.symm hc]
  · simp

lemma lin_apply {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (L : MatrixMap X Y ℂ)
    (M : Matrix X X ℂ) (y y' : Y) :
    L M y y' = ∑ x, ∑ x', M x x' * L (Matrix.single x x' 1) y y' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [show Matrix.single x x' (M x x') = M x x' • Matrix.single x x' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

lemma kron_id_right_apply {X R : Type} [Fintype X] [DecidableEq X] [Fintype R]
    (Ψ : MatrixMap X R ℂ) (Z : Matrix (X × B) (X × B) ℂ) (i j : R) (y y' : B) :
    (Ψ ⊗ₖₘ MatrixMap.id B ℂ) Z (i, y) (j, y') =
      ∑ x, ∑ x', Ψ (Matrix.single x x' 1) i j * Z (x, y) (x', y') := by
  rw [kron_def]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single y']
    · simp [MatrixMap.id]
    · intro c _ hc
      simp [MatrixMap.id, Matrix.single_apply, Ne.symm hc]
      intro h
      exact absurd h hc
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro c' _
    simp [MatrixMap.id, Matrix.single_apply, Ne.symm hc]
    intro h
    exact absurd h hc
  · simp

end Choi


section Choi2

lemma choiState_erasure (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) :
    choiState (erasureChannel d γ) = rhoLam d γ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [choiState_apply]
  rcases b with c | u <;> rcases b' with c' | u'
  · simp only [erasureChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_apply₁₁,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, rhoLam, Fintype.card_fin]
    split_ifs <;> ring
  · simp [erasureChannel, rhoLam]
  · simp [erasureChannel, rhoLam]
  · simp only [erasureChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, rhoLam, Fintype.card_fin]
    by_cases h : a = a'
    · subst h
      rw [Matrix.trace_single_eq_same, if_pos rfl]
      ring
    · rw [if_neg h]
      have : (Matrix.single a a' (1 : ℂ)).trace = 0 := by
        unfold Matrix.trace
        apply Finset.sum_eq_zero
        intro x _
        simp only [Matrix.diag, Matrix.single_apply]
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact h (h1.trans h2.symm)
      rw [this]
      ring

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma choiState_tensorPow (N : MatrixMap A B ℂ) (n : ℕ) :
    choiState (tensorPow N n) = tensorPowState (choiState N) n := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [choiState_apply]
  simp only [tensorPowState, choiState_apply]
  have h1 : tensorPow N n (Matrix.single x x' 1) y y' = ∏ i, N (Matrix.single (x i) (x' i) 1) (y i) (y' i) := by
    simp only [tensorPow, piKron, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x']
      · simp
      · intro b _ hb
        simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      simp [Matrix.single_apply, Ne.symm hb]
    · simp
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [_root_.one_div_pow]

end Choi2

section Etr

lemma rot3' {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- the transpose map of `E` (Kraus operators transposed) -/
noncomputable def Etr (E : MatrixMap X Y ℂ) : MatrixMap Y X ℂ where
  toFun Z := Matrix.of fun i j => ∑ x, ∑ y, Z x y * E (Matrix.single i j 1) x y
  map_add' Z Z' := by
    ext i j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c Z := by
    ext i j
    simp [Finset.mul_sum, mul_assoc]

lemma Etr_single (E : MatrixMap X Y ℂ) (x x' : Y) (i j : X) :
    Etr E (Matrix.single x x' 1) i j = E (Matrix.single i j 1) x x' := by
  simp only [Etr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [Ne.symm hb]
  · simp

lemma Etr_kraus {κ : Type} [Fintype κ] (K : κ → Matrix Y X ℂ) (c : ℝ) (hc : 0 ≤ c) :
    (c : ℂ) • Etr (MatrixMap.of_kraus K K) = MatrixMap.of_kraus
      (fun l => ((Real.sqrt c : ℝ) : ℂ) • (K l)ᵀ) (fun l => ((Real.sqrt c : ℝ) : ℂ) • (K l)ᵀ) := by
  apply LinearMap.ext
  intro Z
  ext i j
  rw [LinearMap.smul_apply, Matrix.smul_apply, of_kraus_apply, Matrix.sum_apply]
  simp only [Etr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, kraus_single_apply,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  have hsq : ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  rw [rot3', Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun y _ =>
    Finset.sum_congr rfl (fun x _ => ?_)))
  rw [← hsq]
  ring

lemma Etr_CP (E : MatrixMap X Y ℂ) (hE : E.IsCompletelyPositive) (c : ℝ) (hc : 0 ≤ c) :
    ((c : ℂ) • Etr E).IsCompletelyPositive := by
  obtain ⟨M, hM⟩ := MatrixMap.IsCompletelyPositive.exists_kraus E hE
  rw [hM, Etr_kraus M c hc]
  exact MatrixMap.of_kraus_isCompletelyPositive _

lemma trace_Etr_one (E : MatrixMap X Y ℂ) (hE : E.IsTracePreserving) :
    (Etr E 1).trace = Fintype.card X := by
  simp only [Etr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag, Matrix.of_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h : ∀ i : X, ∑ x, E (Matrix.single i i 1) x x = 1 := by
    intro i
    have := hE (Matrix.single i i 1)
    rw [Matrix.trace_single_eq_same] at this
    exact this
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Etr


section Comp

variable {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B]
  [DecidableEq B]

lemma choi_comp (d : ℕ) (hd : 1 ≤ d) (E : MatrixMap (Fin d) X ℂ) (Φ : MatrixMap X Y ℂ)
    (D : MatrixMap Y B ℂ) (hX : 0 < Fintype.card X) :
    choiState (D ∘ₗ Φ ∘ₗ E) = (MatrixMap.id (Fin d) ℂ ⊗ₖₘ D)
      ((((((Fintype.card X : ℝ) / d : ℝ) : ℂ) • Etr E) ⊗ₖₘ MatrixMap.id Y ℂ) (choiState Φ)) := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  rw [choiState_apply, kron_id_left_apply]
  simp only [kron_id_right_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Etr_single, choiState_apply, LinearMap.comp_apply]
  rw [lin_apply D]
  simp only [lin_apply Φ (E (Matrix.single i j 1))]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hX' : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  simp only [Finset.sum_mul, Finset.mul_sum, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  push_cast
  field_simp

end Comp

section TrCond

lemma rho_trR (d' : ℕ) (γ : ℝ) (a a' : Fin d') :
    ∑ b, rhoLam d' γ (a, b) (a', b) = if a = a' then (1 / (d' : ℂ)) else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [rhoLam]
  by_cases h : a = a'
  · subst h
    rw [Finset.sum_eq_single a]
    · simp only [and_self, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
        one_smul]
      push_cast
      ring
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  · rw [if_neg h]
    simp only [if_neg h, Finset.sum_const_zero, add_zero]
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h (h1.trans h2.symm)

lemma trR_tensorPow (d' : ℕ) (γ : ℝ) (n : ℕ) :
    traceOutRight (tensorPowState (rhoLam d' γ) n) = ((1 / (d' : ℂ)) ^ n) • 1 := by
  ext x x'
  simp only [traceOutRight, tensorPowState, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← Fintype.prod_sum (fun i b => rhoLam d' γ (x i, b) (x' i, b))]
  simp only [rho_trR]
  by_cases h : x = x'
  · subst h
    simp
  · rw [if_neg h, mul_zero]
    have : ∃ i, x i ≠ x' i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_neg hi]

end TrCond


section Post

variable (d' : ℕ) (s : ℝ)

/-- Kraus operators of the further erasure `C ⊕ F → C ⊕ F` keeping `C` with probability `s` -/
noncomputable def Gk : (Unit ⊕ (Fin d' ⊕ Unit)) → Matrix (Fin d' ⊕ Unit) (Fin d' ⊕ Unit) ℂ
  | Sum.inl _ => Matrix.diagonal (Sum.elim (fun _ => ((Real.sqrt s : ℝ) : ℂ)) (fun _ => 0))
  | Sum.inr (Sum.inl c) => Matrix.of fun u v =>
      if u = Sum.inr () ∧ v = Sum.inl c then ((Real.sqrt (1 - s) : ℝ) : ℂ) else 0
  | Sum.inr (Sum.inr _) => Matrix.of fun u v =>
      if u = Sum.inr () ∧ v = Sum.inr () then 1 else 0

lemma kraus_tp_of {X Y κ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype κ]
    (K : κ → Matrix Y X ℂ) (h : ∑ l, (K l)ᴴ * K l = 1) :
    (MatrixMap.of_kraus K K).IsTracePreserving := by
  intro Z
  rw [of_kraus_apply, Matrix.trace_sum]
  have : ∀ l, (K l * Z * (K l)ᴴ).trace = ((K l)ᴴ * K l * Z).trace := by
    intro l
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, h, Matrix.one_mul]

lemma Gk_tp (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ∑ l, (Gk d' s l)ᴴ * Gk d' s l = 1 := by
  have h1 : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs0]
  have h2 : ((Real.sqrt (1 - s) : ℝ) : ℂ) * ((Real.sqrt (1 - s) : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  ext u v
  rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Gk, Fintype.sum_sum_type,
    Matrix.diagonal_apply, Matrix.of_apply]
  rcases u with u | u <;> rcases v with v | v
  · by_cases huv : u = v
    · subst huv
      simp [Complex.star_def, Complex.conj_ofReal, h1, h2]
    · simp [huv, Ne.symm huv]
  · simp
  · simp
  · simp

lemma collapse2 (a a' : Fin d') (f : Fin d' → Fin d' → ℂ) :
    ∑ x, ∑ a₁, (if a = x ∧ a' = a₁ then f x a₁ else 0) = f a a' := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a']
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb h.2.symm)]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg (fun h => hb h.1.symm)]
  · simp

lemma post_rho (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) :
    (MatrixMap.id (Fin d') ℂ ⊗ₖₘ MatrixMap.of_kraus (Gk d' s) (Gk d' s)) (rhoLam d' t) =
      rhoLam d' (s * t) := by
  have h1 : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs0]
  have h2 : ((Real.sqrt (1 - s) : ℝ) : ℂ) * ((Real.sqrt (1 - s) : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  ext ⟨a, v⟩ ⟨a', v'⟩
  rw [kron_id_left_apply]
  simp only [kraus_single_apply, Gk, Fintype.sum_sum_type, Matrix.diagonal_apply,
    Matrix.of_apply]
  rcases v with c | u <;> rcases v' with c' | u'
  · simp [rhoLam, Complex.star_def, Complex.conj_ofReal]
    rw [collapse2 d' a a' (fun x a₁ => if c = x then ((Real.sqrt s : ℝ) : ℂ) *
      (starRingEnd ℂ) (if c' = a₁ then ((Real.sqrt s : ℝ) : ℂ) else 0) * ((t : ℂ) / d') else 0)]
    by_cases hc : c = a
    · subst hc
      by_cases hc' : c' = a'
      · subst hc'
        simp only [if_true, and_self, Complex.conj_ofReal]
        rw [h1]
        ring
      · simp [hc', Ne.symm hc']
    · simp [hc, Ne.symm hc]
  · simp [rhoLam]
  · simp [rhoLam]
  · simp [rhoLam, Complex.star_def, Complex.conj_ofReal]
    rw [collapse2 d' a a' (fun x a₁ => ((Real.sqrt (1 - s) : ℝ) : ℂ) *
      (starRingEnd ℂ) (if a₁ = x then ((Real.sqrt (1 - s) : ℝ) : ℂ) else 0) * ((t : ℂ) / d'))]
    by_cases ha : a = a'
    · subst ha
      simp only [if_true, Complex.conj_ofReal]
      rw [h2]
      push_cast
      ring
    · simp [ha, Ne.symm ha]

end Post


section Chain

lemma eig_congr {N : Type} [Fintype N] [DecidableEq N] (A A' : Matrix N N ℂ) (h : A = A')
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) : hA.eigenvalues = hA'.eigenvalues := by
  subst h
  rfl

lemma traceDist_symm {N : Type} [Fintype N] [DecidableEq N] (X Y : Matrix N N ℂ) :
    traceDist X Y = traceDist Y X := by
  unfold traceDist traceNorm
  have h : (Y - X)ᴴ * (Y - X) = (X - Y)ᴴ * (X - Y) := by
    rw [← neg_sub X Y, Matrix.conjTranspose_neg, neg_mul_neg]
  rw [eig_congr _ _ h (Matrix.isHermitian_conjTranspose_mul_self (Y - X))
    (Matrix.isHermitian_conjTranspose_mul_self (X - Y))]

set_option maxHeartbeats 1000000 in
lemma ext_chain (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) (d d' : ℕ) (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (γ : ℝ) (hγ : PQExtendible p q (rhoLam d' γ)) (n : ℕ)
    (E : MatrixMap (Fin d) (Fin n → Fin d') ℂ)
    (D : MatrixMap (Fin n → (Fin d' ⊕ Unit)) (Fin d ⊕ Unit) ℂ)
    (hE : IsChannel E) (hD : IsChannel D) :
    PQExtendible p q (choiState (D ∘ₗ tensorPow (erasureChannel d' γ) n ∘ₗ E)) := by
  have hX : 0 < Fintype.card (Fin n → Fin d') := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact pow_pos (by omega) n
  rw [choi_comp d hd E _ D hX, choiState_tensorPow, choiState_erasure d' hd' γ]
  have hc : (0 : ℝ) ≤ (Fintype.card (Fin n → Fin d') : ℝ) / d := by positivity
  have h1 : PQExtendible p q (tensorPowState (rhoLam d' γ) n) := corollary_4 p q hq hqp _ hγ n
  refine lemma_5 p q hq hqp _ ?_ D hD
  refine lemma_6 p q hq hqp _ h1 _ (Etr_CP E hE.1 _ hc) ?_
  rw [trR_tensorPow, LinearMap.smul_apply, map_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_Etr_one E hE.2]
  simp only [Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd'0 : (d' : ℂ) ≠ 0 := by exact_mod_cast (by omega : d' ≠ 0)
  push_cast
  field_simp
  rw [← mul_pow, mul_one_div_cancel hd'0, one_pow]

end Chain


section Main10

set_option maxHeartbeats 2000000 in
theorem main10 (d d' : ℕ) (hd : 2 ≤ d) (γ lam : ℝ) (hγ : 0 ≤ γ) (hγlam : γ < lam)
    (hlam : lam ≤ 1 / 2) :
    ¬ Simulates (erasureChannel d' γ) (erasureChannel d lam) := by
  classical
  intro hsim
  obtain ⟨E, D, hE, hD, hT⟩ := hsim
  have hd1 : 1 ≤ d := by omega
  rcases Nat.eq_zero_or_pos d' with hd0 | hd'pos
  · subst hd0
    have h := (hE 1).2 (1 : Matrix (Fin d) (Fin d) ℂ)
    rw [Matrix.trace_one, Fintype.card_fin] at h
    have h0 : ((E 1) (1 : Matrix (Fin d) (Fin d) ℂ)).trace = 0 := by
      unfold Matrix.trace
      apply Finset.sum_eq_zero
      intro x _
      exact Fin.elim0 (x 0)
    rw [h0] at h
    have : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    exact this h.symm
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hγlam
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt hγ hr1
  have hr0' : (0 : ℚ) < r := by exact_mod_cast hr0
  have hnum : 0 < r.num := Rat.num_pos.mpr hr0'
  set a : ℕ := r.num.toNat with ha_def
  set b : ℕ := r.den with hb_def
  have ha : ((a : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
  have hb : 0 < b := r.den_pos
  have hrab : (r : ℝ) = (a : ℝ) / b := by
    rw [Rat.cast_def]
    congr 1
    rw [← ha]
    push_cast
    rfl
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h2ab : 2 * a ≤ b := by
    have h1 : (a : ℝ) / b < 1 / 2 := by rw [← hrab]; linarith
    rw [div_lt_div_iff₀ hbR (by norm_num)] at h1
    have : ((2 * a : ℕ) : ℝ) < b := by push_cast; linarith
    exact_mod_cast this.le
  have hq1 : 1 ≤ a := by omega
  have hqp : a ≤ b - a := by omega
  have ht : (a : ℝ) / (((b - a : ℕ) : ℝ) + (a : ℝ)) = (r : ℝ) := by
    rw [hrab, Nat.cast_sub (by omega : a ≤ b)]
    ring_nf
  -- the resource's Choi state is `(b-a, a)`-extendible
  have hγext : PQExtendible (b - a) a (rhoLam d' γ) := by
    have h7 := lemma_7 (b - a) a hq1 hqp d' hd'pos
    rw [ht] at h7
    set sp : ℝ := γ / r with hsp
    have hs0 : 0 ≤ sp := div_nonneg hγ hr0.le
    have hs1 : sp ≤ 1 := by rw [hsp, div_le_one hr0]; linarith
    have hpost := post_rho d' sp hs0 hs1 (r : ℝ)
    have hsr : sp * (r : ℝ) = γ := by rw [hsp]; field_simp
    have hG : IsChannel (MatrixMap.of_kraus (Gk d' sp) (Gk d' sp)) :=
      ⟨MatrixMap.of_kraus_isCompletelyPositive _, kraus_tp_of _ (Gk_tp d' sp hs0 hs1)⟩
    have h5 := lemma_5 (b - a) a hq1 hqp _ h7 _ hG
    rw [hpost, hsr] at h5
    exact h5
  -- constants
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam0 : 0 < lam := by linarith
  have hlam1 : lam ≤ 1 := by linarith
  set lam' : ℝ := (r : ℝ) with hlam'def
  have hgap : lam' < lam := hr2
  set B : ℝ := 4 * d / (lam * (d - 1)) with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    apply div_nonneg (by linarith)
    apply mul_nonneg hlam0.le
    linarith
  set ε0 : ℝ := min (lam / 2) ((lam - lam') / (2 * (1 + B))) with hε0
  have hε0pos : 0 < ε0 := by
    rw [hε0]
    apply lt_min (by linarith)
    apply div_pos (by linarith)
    linarith
  have hev := hT (Iio_mem_nhds hε0pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hNlt := hN N le_rfl
  simp only [Set.mem_preimage, Set.mem_Iio, simError] at hNlt
  rw [choiState_erasure d hd1 lam] at hNlt
  have hJ := ext_chain (b - a) a hq1 hqp d d' hd1 hd'pos γ hγext N (E N) (D N) (hE N) (hD N)
  obtain ⟨m, σ, hσ, hext⟩ := hJ
  set J := choiState (D N ∘ₗ tensorPow (erasureChannel d' γ) N ∘ₗ E N) with hJdef
  let Rf : ∀ S : Finset (Fin (b - a + a)), MatrixMap ((i : {i // i ∈ S}) → Fin (m i))
      (Fin d ⊕ Unit) ℂ := fun S => if h : S.card = a then Classical.choose (hext S h) else 0
  have hRf : ∀ S : Finset (Fin (b - a + a)), ∀ h : S.card = a, IsChannel (Rf S) ∧
      (MatrixMap.id (Fin d) ℂ ⊗ₖₘ Rf S) (marginal S σ) = J := by
    intro S h
    simp only [Rf, dif_pos h]
    exact Classical.choose_spec (hext S h)
  set ε := traceDist J (rhoLam d lam) with hεdef
  have hεsymm : ε = traceDist (rhoLam d lam) J := traceDist_symm _ _
  have hεnn : 0 ≤ ε := by
    rw [hεdef]
    unfold traceDist traceNorm
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hε1 : ε ≤ ε0 := by rw [hεsymm]; exact hNlt.le
  have hε2 : ε0 ≤ lam / 2 := min_le_left _ _
  have hε3 : ε0 ≤ (lam - lam') / (2 * (1 + B)) := min_le_right _ _
  have hεlam : ε < lam := by linarith
  have hmain := main17 (b - a + a) a d hq1 (by omega) hd m σ hσ lam ε hεnn hεlam hlam1 Rf
    (fun S hS => (hRf S hS).1) (fun S hS => by rw [(hRf S hS).2])
  have hk : ((a : ℕ) : ℝ) / ((b - a + a : ℕ) : ℝ) = lam' := by
    rw [Nat.cast_add]
    exact ht
  rw [hk] at hmain
  have hpq' : (0 : ℝ) < ((b - a + a : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((b - a + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - a + a)
    linarith
  have hle2 : lam / 2 ≤ lam - ε := by linarith
  have hfrac : 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) ≤ B := by
    rw [hB]
    have hd1' : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : (0 : ℝ) ≤ 4 * d * ((d : ℝ) - 1) := mul_nonneg (by linarith) hd1'.le
    have h := mul_le_mul_of_nonneg_left hle2 hc
    nlinarith [h]
  have hnk : (((b - a + a : ℕ) : ℝ) - (a : ℝ)) / ((b - a + a : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpq']
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hterm : 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) *
      ((((b - a + a : ℕ) : ℝ) - (a : ℝ)) / ((b - a + a : ℕ) : ℝ)) ≤ B := by
    have h0 : 0 ≤ 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) := by
      apply div_nonneg (by linarith)
      apply mul_nonneg (by linarith)
      linarith
    calc 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) *
          ((((b - a + a : ℕ) : ℝ) - (a : ℝ)) / ((b - a + a : ℕ) : ℝ))
        ≤ 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) * 1 := mul_le_mul_of_nonneg_left hnk h0
      _ ≤ B := by rw [mul_one]; exact hfrac
  have hbound : ε * (1 + 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) *
      ((((b - a + a : ℕ) : ℝ) - (a : ℝ)) / ((b - a + a : ℕ) : ℝ))) ≤ (lam - lam') / 2 := by
    calc ε * (1 + 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) *
          ((((b - a + a : ℕ) : ℝ) - (a : ℝ)) / ((b - a + a : ℕ) : ℝ)))
        ≤ ε * (1 + B) := mul_le_mul_of_nonneg_left (by linarith) hεnn
      _ ≤ (lam - lam') / (2 * (1 + B)) * (1 + B) :=
          mul_le_mul_of_nonneg_right (hε1.trans hε3) (by linarith)
      _ = (lam - lam') / 2 := by
          field_simp
  linarith

end Main10


section Quant

open Filter Topology

lemma root_bound (S P ε : ℝ) (h : ε ^ 2 - S * ε + P ≤ 0) :
    (S - Real.sqrt (S ^ 2 - 4 * P)) / 2 ≤ ε := by
  have h1 : (2 * ε - S) ^ 2 ≤ S ^ 2 - 4 * P := by nlinarith
  have h2 := Real.abs_le_sqrt h1
  have h3 := neg_abs_le (2 * ε - S)
  linarith

set_option maxHeartbeats 2000000 in
lemma err_lower (d d' : ℕ) (hd : 2 ≤ d) (hd' : 1 ≤ d') (γ lam : ℝ) (hγ : 0 ≤ γ)
    (hlam : lam ≤ 1) (hlam0 : 0 < lam) (a b : ℕ) (hq1 : 1 ≤ a) (h2ab : 2 * a ≤ b)
    (hγt : γ ≤ (a : ℝ) / b)
    (E : ∀ n : ℕ, MatrixMap (Fin d) (Fin n → Fin d') ℂ)
    (D : ∀ n : ℕ, MatrixMap (Fin n → (Fin d' ⊕ Unit)) (Fin d ⊕ Unit) ℂ)
    (hE : ∀ n, IsChannel (E n)) (hD : ∀ n, IsChannel (D n)) (n : ℕ) (c' : ℝ)
    (hc' : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ c') :
    lam ≤ simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n) ∨
      (lam - (a : ℝ) / b - simError (erasureChannel d lam) (E n)
        (tensorPow (erasureChannel d' γ) n) (D n)) *
        (lam - simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n)) ≤
        simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n) * c' *
          (1 - (a : ℝ) / b) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hb : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hqp : a ≤ b - a := by omega
  have ht : (a : ℝ) / (((b - a : ℕ) : ℝ) + (a : ℝ)) = (a : ℝ) / b := by
    rw [Nat.cast_sub (by omega : a ≤ b)]
    ring_nf
  set t : ℝ := (a : ℝ) / b with htdef
  have ht0 : 0 < t := by
    rw [htdef]
    have : (1 : ℝ) ≤ a := by exact_mod_cast hq1
    positivity
  have hγext : PQExtendible (b - a) a (rhoLam d' γ) := by
    have h7 := lemma_7 (b - a) a hq1 hqp d' hd'
    rw [ht] at h7
    set sp : ℝ := γ / t with hsp
    have hs0 : 0 ≤ sp := div_nonneg hγ ht0.le
    have hs1 : sp ≤ 1 := by rw [hsp, div_le_one ht0]; exact hγt
    have hpost := post_rho d' sp hs0 hs1 t
    have hsr : sp * t = γ := by rw [hsp]; field_simp
    have hG : IsChannel (MatrixMap.of_kraus (Gk d' sp) (Gk d' sp)) :=
      ⟨MatrixMap.of_kraus_isCompletelyPositive _, kraus_tp_of _ (Gk_tp d' sp hs0 hs1)⟩
    have h5 := lemma_5 (b - a) a hq1 hqp _ h7 _ hG
    rw [hpost, hsr] at h5
    exact h5
  set ε := simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n)
    with hεdef0
  by_cases hεl : lam ≤ ε
  · exact Or.inl hεl
  push Not at hεl
  right
  have hJ := ext_chain (b - a) a hq1 hqp d d' hd1 hd' γ hγext n (E n) (D n) (hE n) (hD n)
  obtain ⟨m, σ, hσ, hext⟩ := hJ
  set J := choiState (D n ∘ₗ tensorPow (erasureChannel d' γ) n ∘ₗ E n) with hJdef
  let Rf : ∀ S : Finset (Fin (b - a + a)), MatrixMap ((i : {i // i ∈ S}) → Fin (m i))
      (Fin d ⊕ Unit) ℂ := fun S => if h : S.card = a then Classical.choose (hext S h) else 0
  have hRf : ∀ S : Finset (Fin (b - a + a)), ∀ h : S.card = a, IsChannel (Rf S) ∧
      (MatrixMap.id (Fin d) ℂ ⊗ₖₘ Rf S) (marginal S σ) = J := by
    intro S h
    simp only [Rf, dif_pos h]
    exact Classical.choose_spec (hext S h)
  have hεJ : ε = traceDist J (rhoLam d lam) := by
    rw [hεdef0, simError, choiState_erasure d hd1 lam, traceDist_symm]
  have hεnn : 0 ≤ ε := by
    rw [hεJ]
    unfold traceDist traceNorm
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hmain := main17 (b - a + a) a d hq1 (by omega) hd m σ hσ lam ε hεnn hεl hlam Rf
    (fun S hS => (hRf S hS).1) (fun S hS => by rw [(hRf S hS).2, ← hεJ])
  have hk : ((a : ℕ) : ℝ) / ((b - a + a : ℕ) : ℝ) = t := by
    rw [Nat.cast_add]
    exact ht
  have hnk : (((b - a + a : ℕ) : ℝ) - (a : ℝ)) / ((b - a + a : ℕ) : ℝ) = 1 - t := by
    rw [← hk]
    have : ((b - a + a : ℕ) : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ ((b - a + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - a + a)
      linarith
    field_simp
  rw [hk, hnk] at hmain
  have hle : 0 < lam - ε := by linarith
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1' : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1t : 0 ≤ 1 - t := by
    rw [htdef]
    have : (a : ℝ) / b ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hbR (by norm_num)]
      have : ((2 * a : ℕ) : ℝ) ≤ b := by exact_mod_cast h2ab
      push_cast at this
      linarith
    linarith
  have hfr : 2 * (d : ℝ) / ((lam - ε) * ((d : ℝ) - 1)) = (2 * (d : ℝ) / ((d : ℝ) - 1)) / (lam - ε) := by
    field_simp
  rw [hfr] at hmain
  have key : (lam - t - ε) * (lam - ε) ≤ ε * (2 * (d : ℝ) / ((d : ℝ) - 1)) * (1 - t) := by
    have h2 : lam - t - ε ≤ ε * ((2 * (d : ℝ) / ((d : ℝ) - 1)) / (lam - ε) * (1 - t)) := by
      linarith
    have h3 : (lam - t - ε) * (lam - ε) ≤
        ε * ((2 * (d : ℝ) / ((d : ℝ) - 1)) / (lam - ε) * (1 - t)) * (lam - ε) :=
      mul_le_mul_of_nonneg_right h2 hle.le
    calc (lam - t - ε) * (lam - ε) ≤
        ε * ((2 * (d : ℝ) / ((d : ℝ) - 1)) / (lam - ε) * (1 - t)) * (lam - ε) := h3
      _ = ε * (2 * (d : ℝ) / ((d : ℝ) - 1)) * (1 - t) := by
          field_simp
  calc (lam - t - ε) * (lam - ε) ≤ ε * (2 * (d : ℝ) / ((d : ℝ) - 1)) * (1 - t) := key
    _ ≤ ε * c' * (1 - t) := by
        apply mul_le_mul_of_nonneg_right _ h1t
        exact mul_le_mul_of_nonneg_left hc' hεnn

end Quant


section Quant2

open Filter Topology

set_option maxHeartbeats 2000000 in
theorem main18gen (d d' : ℕ) (hd : 2 ≤ d) (γ lam : ℝ) (hγ : 0 ≤ γ) (hγlam : γ < lam)
    (hlam : lam ≤ 1 / 2)
    (E : ∀ n : ℕ, MatrixMap (Fin d) (Fin n → Fin d') ℂ)
    (D : ∀ n : ℕ, MatrixMap (Fin n → (Fin d' ⊕ Unit)) (Fin d ⊕ Unit) ℂ)
    (hE : ∀ n, IsChannel (E n)) (hD : ∀ n, IsChannel (D n)) (c' : ℝ)
    (hc' : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ c') :
    ∀ b0 : ℝ, b0 < lam - (Real.sqrt ((c' * (1 - γ) - γ) ^ 2 + 4 * lam * (c' * (1 - γ))) -
        (c' * (1 - γ) - γ)) / 2 →
      ∀ᶠ n in atTop,
        b0 ≤ simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n) := by
  classical
  intro b0 hb0
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc'0 : 0 ≤ c' := by
    have : 0 ≤ 2 * (d : ℝ) / ((d : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    linarith
  have hlam0 : 0 < lam := by linarith
  -- d' = 0 is impossible
  rcases Nat.eq_zero_or_pos d' with hd0 | hd'pos
  · subst hd0
    exfalso
    have h := (hE 1).2 (1 : Matrix (Fin d) (Fin d) ℂ)
    rw [Matrix.trace_one, Fintype.card_fin] at h
    have h0 : ((E 1) (1 : Matrix (Fin d) (Fin d) ℂ)).trace = 0 := by
      unfold Matrix.trace
      apply Finset.sum_eq_zero
      intro x _
      exact Fin.elim0 (x 0)
    rw [h0] at h
    have : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    exact this h.symm
  let S : ℝ → ℝ := fun t => 2 * lam - t + c' * (1 - t)
  let P : ℝ → ℝ := fun t => lam * (lam - t)
  let F : ℝ → ℝ := fun t => (S t - Real.sqrt (S t ^ 2 - 4 * P t)) / 2
  have hFγ : F γ = lam - (Real.sqrt ((c' * (1 - γ) - γ) ^ 2 + 4 * lam * (c' * (1 - γ))) -
      (c' * (1 - γ) - γ)) / 2 := by
    simp only [F, S, P]
    have : (2 * lam - γ + c' * (1 - γ)) ^ 2 - 4 * (lam * (lam - γ)) =
        (c' * (1 - γ) - γ) ^ 2 + 4 * lam * (c' * (1 - γ)) := by ring
    rw [this]
    ring
  have hFc : Continuous F := by
    simp only [F, S, P]
    fun_prop
  have hev : ∀ᶠ t in 𝓝 γ, b0 < F t := by
    have := hFc.continuousAt (x := γ)
    exact this.eventually (lt_mem_nhds (by rw [hFγ]; exact hb0))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show γ < min (γ + δ) lam by
    apply lt_min (by linarith) hγlam)
  have hr2a : (r : ℝ) < γ + δ := lt_of_lt_of_le hr2 (min_le_left _ _)
  have hr2b : (r : ℝ) < lam := lt_of_lt_of_le hr2 (min_le_right _ _)
  have hFr : b0 < F r := by
    apply hδb
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt hγ hr1
  have hr0' : (0 : ℚ) < r := by exact_mod_cast hr0
  have hnum : 0 < r.num := Rat.num_pos.mpr hr0'
  set a : ℕ := r.num.toNat with ha_def
  set b : ℕ := r.den with hb_def
  have ha : ((a : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
  have hb : 0 < b := r.den_pos
  have hrab : (r : ℝ) = (a : ℝ) / b := by
    rw [Rat.cast_def]
    congr 1
    rw [← ha]
    push_cast
    rfl
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h2ab : 2 * a ≤ b := by
    have h1 : (a : ℝ) / b < 1 / 2 := by rw [← hrab]; linarith
    rw [div_lt_div_iff₀ hbR (by norm_num)] at h1
    have : ((2 * a : ℕ) : ℝ) < b := by push_cast; linarith
    exact_mod_cast this.le
  have hq1 : 1 ≤ a := by omega
  have hγt : γ ≤ (a : ℝ) / b := by rw [← hrab]; exact hr1.le
  refine Filter.Eventually.of_forall (fun n => ?_)
  have hlow := err_lower d d' hd hd'pos γ lam hγ (by linarith) hlam0 a b hq1 h2ab hγt E D hE hD n
    c' hc'
  set ε := simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n)
  rw [← hrab] at hlow
  have hFle : ∀ u : ℝ, u ^ 2 - S r * u + P r ≤ 0 → F r ≤ u := fun u hu => root_bound _ _ _ hu
  rcases hlow with h | h
  · have hq : lam ^ 2 - S r * lam + P r ≤ 0 := by
      simp only [S, P]
      have : 0 ≤ c' * (1 - (r : ℝ)) * lam := by
        apply mul_nonneg (mul_nonneg hc'0 (by linarith)) hlam0.le
      nlinarith
    have := hFle lam hq
    linarith
  · have hq : ε ^ 2 - S r * ε + P r ≤ 0 := by
      simp only [S, P]
      nlinarith [h]
    have := hFle ε hq
    linarith

end Quant2

end T10
end DistMonogamy

open Filter
open DistMonogamy

/-- Theorem 11 (Quantitative Hastings' Conjecture), arXiv:2607.08591v2, p. 4. Let
`0 ≤ γ < λ ≤ 1/2`, the target `N_λ` with any input dimension `d ≥ 2` and the resource `N_γ` with
any input dimension `d'`. For every sequence of encoder–decoder channels `(E_n, D_n)`,
`liminf_{n→∞} ½ ‖J_{N_λ} − J_{D_n ∘ N_γ^{⊗n} ∘ E_n}‖₁
  ≥ λ − ½ (√((4 − 5γ)² + 16λ(1 − γ)) − (4 − 5γ))`.
The liminf bound is stated as: every `b` below the bound is eventually below the error. -/
theorem solution (d d' : ℕ) (hd : 2 ≤ d) (γ lam : ℝ) (hγ : 0 ≤ γ) (hγlam : γ < lam)
    (hlam : lam ≤ 1 / 2)
    (E : ∀ n : ℕ, MatrixMap (Fin d) (Fin n → Fin d') ℂ)
    (D : ∀ n : ℕ, MatrixMap (Fin n → (Fin d' ⊕ Unit)) (Fin d ⊕ Unit) ℂ)
    (hE : ∀ n, IsChannel (E n)) (hD : ∀ n, IsChannel (D n)) :
    ∀ b : ℝ, b < lam - (Real.sqrt ((4 - 5 * γ) ^ 2 + 16 * lam * (1 - γ)) - (4 - 5 * γ)) / 2 →
      ∀ᶠ n in atTop,
        b ≤ simError (erasureChannel d lam) (E n) (tensorPow (erasureChannel d' γ) n) (D n) := by
  intro b hb
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  apply DistMonogamy.T10.main18gen d d' hd γ lam hγ hγlam hlam E D hE hD 4 h4 b
  have e1 : (4 * (1 - γ) - γ) = 4 - 5 * γ := by ring
  have e2 : 4 * lam * (4 * (1 - γ)) = 16 * lam * (1 - γ) := by ring
  rw [e1, e2]
  exact hb
