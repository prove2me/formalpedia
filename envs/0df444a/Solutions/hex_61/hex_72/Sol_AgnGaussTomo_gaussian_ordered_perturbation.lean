-- Prove2me | solution 1 for AgnGaussTomo.gaussian_ordered_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:30:12.963965+00:00
-- url     : https://prove2.me/submissions/09dcb993-679d-4dff-8d8d-7fb566356d55

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_c1.hex_a8.Thm_BosonicLearn_isDensity_of_posSemidef
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval
import Theorems.hex_66.hex_8b.Thm_BosonicLearn_gaussianAt_of_characteristic
import Theorems.hex_ff.hex_3c.Thm_BosonicResources_gaussian_covariance_uncertainty
import Theorems.hex_f6.hex_bc.Thm_BosonicLearn_cov_perturbation_classical
import Theorems.hex_19.hex_77.Thm_BosonicLearn_lemma_18_classical
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization

/-! The Fock-space Weyl transport below is reused from the published proof of
`BosonicResources.one_mode_gaussian_trace_transfer`. Its orbit and transport lemmas
apply in any finite number of modes. The positive symplectic minorant argument
following these lemmas provides the required multimode change of coordinates. -/

section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize IsDensity IsTraceClass
  NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory
open scoped ENNReal Matrix

open BosonicLearn

namespace GaussianLearningKL.Fock
noncomputable section

/-! ### `ℓ²` basics -/

open Classical in
/-- The basis vector `e_i` of `ℓ²(I)`. -/
def bv {I : Type} (i : I) : Hilbert I := lp.single 2 i (1 : ℂ)

lemma bv_apply_self {I : Type} (i : I) : (bv i : Hilbert I) i = 1 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp

lemma bv_apply_ne {I : Type} {i j : I} (h : j ≠ i) : (bv i : Hilbert I) j = 0 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp [h]

lemma inner_bv_left {I : Type} (i : I) (x : Hilbert I) : inner ℂ (bv i) x = x i := by
  classical
  unfold bv
  rw [lp.inner_single_left]
  simp

lemma inner_bv_right {I : Type} (i : I) (x : Hilbert I) :
    inner ℂ x (bv i) = star (x i) := by
  classical
  unfold bv
  rw [lp.inner_single_right]
  simp

lemma norm_bv {I : Type} (i : I) : ‖(bv i : Hilbert I)‖ = 1 := by
  classical
  unfold bv
  rw [lp.norm_single (by norm_num)]
  simp

lemma hasSum_bv {I : Type} (x : Hilbert I) : HasSum (fun i => x i • (bv i : Hilbert I)) x := by
  classical
  have h := lp.hasSum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) x
  refine h.congr_fun fun i => ?_
  unfold bv
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Coordinates of the image of a vector under a bounded operator. -/
lemma clm_apply_hasSum {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I) :
    HasSum (fun w => y w * (A (bv w)) u) ((A y) u) := by
  have h := ((innerSL ℂ (bv u)).comp A).hasSum (hasSum_bv y)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_bv_left, map_smul,
    smul_eq_mul] at h
  exact h

/-- A bounded operator on `ℓ²` is determined by its matrix. -/
lemma clm_ext {I : Type} {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ v u, (A (bv v)) u = (B (bv v)) u) : A = B := by
  ext y u
  refine (clm_apply_hasSum A y u).unique ?_
  refine (clm_apply_hasSum B y u).congr_fun fun w => ?_
  rw [h]

lemma lp_sum_sq_le {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- Cauchy–Schwarz in `ℓ²`, in absolute form. -/
lemma lp_cs {I : Type} (l r : Hilbert I) :
    Summable (fun u => ‖l u‖ * ‖r u‖) ∧ ∑' u, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
  have hb : ∀ s : Finset I, ∑ u ∈ s, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
    intro s
    calc ∑ u ∈ s, ‖l u‖ * ‖r u‖
        ≤ √(∑ u ∈ s, ‖l u‖ ^ 2) * √(∑ u ∈ s, ‖r u‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ √(‖l‖ ^ 2) * √(‖r‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (lp_sum_sq_le l s)) (Real.sqrt_le_sqrt (lp_sum_sq_le r s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖l‖ * ‖r‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs := summable_of_sum_le (fun _ => by positivity) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-! ### Nuclear operators on `ℓ²` -/

/-- The matrix of a bounded operator. -/
def matOf {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ :=
  fun u v => (A (bv v)) u

/-- `A = ∑ₖ |lₖ⟩⟨rₖ|` strongly, with `∑ₖ ‖lₖ‖‖rₖ‖ < ∞`. -/
def IsNuc {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I) : Prop :=
  Summable (fun k => ‖l k‖ * ‖r k‖) ∧ ∀ x, HasSum (fun k => inner ℂ (r k) x • l k) (A x)

/-- The operator `∑ₖ |lₖ⟩⟨rₖ|`. -/
def nucOp {I : Type} (l r : ℕ → Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, (innerSL ℂ (r k)).smulRight (l k)

lemma nucOp_isNuc {I : Type} (l r : ℕ → Hilbert I)
    (h : Summable (fun k => ‖l k‖ * ‖r k‖)) : IsNuc (nucOp l r) l r := by
  refine ⟨h, fun x => ?_⟩
  have hs : Summable (fun k => (innerSL ℂ (r k)).smulRight (l k)) := by
    refine Summable.of_norm ?_
    refine h.congr fun k => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  have h2 := (ContinuousLinearMap.apply ℂ (Hilbert I) x).hasSum hs.hasSum
  simpa [nucOp] using h2

lemma isNuc_entry {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) (u v : I) : HasSum (fun k => l k u * star (r k v)) (matOf A u v) := by
  have h2 := (innerSL ℂ (bv u)).hasSum (h.2 (bv v))
  simp only [innerSL_apply_apply, inner_bv_left, inner_bv_right, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  refine h2.congr_fun fun k => ?_
  ring

/-- The nuclear expansion of the matrix of a nuclear operator. -/
def expOf {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : NuclearExpansion (matOf A) :=
  ⟨l, r, h.1, fun i j => (isNuc_entry h i j).tsum_eq.symm⟩

/-- A nuclear expansion of the matrix of an operator is a nuclear decomposition of the operator. -/
lemma isNuc_of_exp {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (e : NuclearExpansion (matOf A)) : IsNuc A e.left e.right := by
  have h := nucOp_isNuc e.left e.right e.summable
  have hA : nucOp e.left e.right = A := by
    refine clm_ext fun v u => ?_
    have h1 := (isNuc_entry h u v).tsum_eq
    rw [← e.coefficients u v] at h1
    exact h1.symm
  rwa [hA] at h

/-- Every trace-class array is the matrix of a nuclear operator. -/
lemma exists_op {I : Type} (X : Matrix I I ℂ) (hX : IsTraceClass X) :
    ∃ (T : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I), IsNuc T l r ∧ matOf T = X := by
  obtain ⟨e⟩ := hX
  have h := nucOp_isNuc e.left e.right e.summable
  refine ⟨nucOp e.left e.right, e.left, e.right, h, ?_⟩
  funext u v
  rw [e.coefficients u v]
  exact (isNuc_entry h u v).tsum_eq.symm

lemma isNuc_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L (V.symm : Hilbert I →L[ℂ] Hilbert I))
      (fun k => V (l k)) (fun k => V (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := (V : Hilbert I →L[ℂ] Hilbert I).hasSum (h.2 (V.symm x))
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

lemma isNuc_comp {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc (A ∘L (V : Hilbert I →L[ℂ] Hilbert I)) l (fun k => V.symm (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := h.2 (V x)
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- The trace of a nuclear operator. -/
lemma isNuc_trace {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : HasSum (fun u => matOf A u u) (∑' k, inner ℂ (r k) (l k)) := by
  set f : ℕ × I → ℂ := fun p => l p.1 p.2 * star (r p.1 p.2) with hf
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · refine (lp_cs (l k) (r k)).1.congr fun u => ?_
      simp [hf]
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) h.1
      refine le_trans (le_of_eq ?_) (lp_cs (l k) (r k)).2
      refine tsum_congr fun u => ?_
      simp [hf]
  have h1 : ∀ k, HasSum (fun u => f (k, u)) (inner ℂ (r k) (l k)) := by
    intro k
    have h3 := lp.hasSum_inner (𝕜 := ℂ) (r k) (l k)
    refine h3.congr_fun fun u => ?_
    simp [hf]
  have h2 : ∀ u, HasSum (fun k => f (k, u)) (matOf A u u) := fun u => isNuc_entry h u u
  have h4 : HasSum (fun k => inner ℂ (r k) (l k)) (∑' p, f p) := hfs.hasSum.prod_fiberwise h1
  rw [h4.tsum_eq]
  have h5 : HasSum (fun p : I × ℕ => f p.swap) (∑' p, f p) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hfs.hasSum
  exact h5.prod_fiberwise h2

/-! ### Positivity and densities -/

lemma quad_form {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (s : Finset I) (z : I → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j =
      inner ℂ (∑ i ∈ s, z i • (bv i : Hilbert I)) (A (∑ i ∈ s, z i • (bv i : Hilbert I))) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, inner_bv_left]
  unfold matOf
  rw [Complex.star_def]
  ring

/-- Positivity of the quadratic form of an operator. -/
def IsPos {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Prop :=
  ∀ y : Hilbert I, (inner ℂ y (A y)).im = 0 ∧ 0 ≤ (inner ℂ y (A y)).re

lemma isPos_of_matrix {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (h : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).re) : IsPos A := by
  intro y
  have hc : Continuous (fun x : Hilbert I => inner ℂ x (A x)) := by fun_prop
  have ht : Filter.Tendsto (fun s : Finset I => inner ℂ (∑ i ∈ s, y i • (bv i : Hilbert I))
      (A (∑ i ∈ s, y i • (bv i : Hilbert I)))) Filter.atTop (nhds (inner ℂ y (A y))) :=
    (hc.tendsto y).comp (hasSum_bv y)
  have hcl : IsClosed {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  refine hcl.mem_of_tendsto ht (Filter.Eventually.of_forall fun s => ?_)
  rw [← quad_form]
  exact h s (fun i => y i)

lemma matOf_isPos {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} (h : IsPos A)
    (s : Finset I) (z : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).re := by
  rw [quad_form]
  exact h _

lemma isPos_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} (h : IsPos A) :
    IsPos ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L (V.symm : Hilbert I →L[ℂ] Hilbert I)) := by
  intro y
  have h1 : inner ℂ y (((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I)) y) = inner ℂ (V.symm y) (A (V.symm y)) := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
    rfl
  rw [h1]
  exact h _

/-- Unitary conjugation maps densities to densities. -/
lemma density_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (hA : IsNuc A l r)
    (hd : IsDensity (matOf A)) :
    IsDensity (matOf ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I))) := by
  have hA' := isNuc_conj V hA
  refine ⟨⟨expOf hA'⟩, fun s z => matOf_isPos (isPos_conj V (isPos_of_matrix A hd.2.1)) s z, ?_⟩
  have h1 := Complex.hasSum_re (isNuc_trace hA)
  have h2 := Complex.hasSum_re (isNuc_trace hA')
  have h3 : (∑' k, inner ℂ (V (r k)) (V (l k))) = ∑' k, inner ℂ (r k) (l k) := by simp
  have h5 : (∑' k, inner ℂ (r k) (l k)).re = 1 := by
    rw [← hd.2.2.2]
    exact h1.tsum_eq.symm
  rw [h3, h5] at h2
  exact ⟨h2.summable, h2.tsum_eq⟩

/-! ### The multi-mode displacement operators -/

/-- The kernel of the multi-mode displacement `D(z)`. -/
def Kd {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) : ℂ :=
  ∏ j, displacementMatrix (z j) (u j) (w j)

/-- The Weyl phase. -/
def ph {n : ℕ} (a b : Fin n → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

lemma ph_neg_self {n : ℕ} (z : Fin n → ℂ) : ph (-z) z = 1 := by
  unfold ph
  refine Finset.prod_eq_one fun j _ => ?_
  have h : ((-z) j * star (z j) - star ((-z) j) * z j) / 2 = 0 := by
    simp only [Pi.neg_apply, star_neg]
    ring
  rw [h, Complex.exp_zero]

lemma Kd_neg {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) :
    Kd (-z) w u = star (Kd z u w) := by
  unfold Kd
  rw [star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (displacementMatrix_unitary (z j) (w j) (u j)).1

lemma Kd_zero {n : ℕ} (u w : Fin n → ℕ) :
    Kd (0 : Fin n → ℂ) u w = if u = w then 1 else 0 := by
  unfold Kd
  have h : ∀ j, displacementMatrix ((0 : Fin n → ℂ) j) (u j) (w j) =
      if u j = w j then 1 else 0 := fun j => (displacementMatrix_unitary 0 (u j) (w j)).2.1
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_zero]
  simp [funext_iff]

lemma Kd_mul {n : ℕ} (a b : Fin n → ℂ) (u v : Fin n → ℕ) :
    Summable (fun w : Fin n → ℕ => ‖Kd a u w‖ * ‖Kd b w v‖) ∧
    HasSum (fun w : Fin n → ℕ => Kd a u w * Kd b w v) (ph a b * Kd (a + b) u v) := by
  obtain ⟨h1, h2⟩ := displacementMatrix_prod_mul a b u v
  refine ⟨h1, ?_⟩
  unfold ph Kd
  rw [← Finset.prod_mul_distrib]
  exact h2

lemma Kd_col_memℓp {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) :
    Memℓp (fun u : Fin n → ℕ => Kd z u w) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (Kd_mul (-z) z w w).1.congr fun u => ?_
  rw [Kd_neg, norm_star]
  simp [sq]

/-- The `w`-th column of `D(z)`, as a vector of `ℓ²`. -/
def colV {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Hilbert (Fin n → ℕ) :=
  ⟨fun u => Kd z u w, Kd_col_memℓp z w⟩

lemma colV_apply {n : ℕ} (z : Fin n → ℂ) (w u : Fin n → ℕ) : colV z w u = Kd z u w := rfl

lemma colV_inner {n : ℕ} (z : Fin n → ℂ) (w w' : Fin n → ℕ) :
    inner ℂ (colV z w) (colV z w') = if w = w' then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have h := (Kd_mul (-z) z w w').2
  rw [neg_add_cancel, Kd_zero, ph_neg_self, one_mul] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Kd_neg, colV_apply, colV_apply]
  simp [mul_comm]

lemma colV_orthonormal {n : ℕ} (z : Fin n → ℂ) : Orthonormal ℂ (colV z) := by
  classical
  rw [orthonormal_iff_ite]
  intro w w'
  convert colV_inner z w w'

/-- The displacement `D(z)` as an isometry of `ℓ²`. -/
def Dop {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) →ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  (colV_orthonormal z).orthogonalFamily.linearIsometry

lemma Dop_bv {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Dop z (bv w) = colV z w := by
  classical
  unfold Dop bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

lemma Dop_apply {n : ℕ} (z : Fin n → ℂ) (y : Hilbert (Fin n → ℕ)) (u : Fin n → ℕ) :
    HasSum (fun w => y w * Kd z u w) ((Dop z y) u) := by
  have h := clm_apply_hasSum (Dop z).toContinuousLinearMap y u
  simpa [Dop_bv, colV_apply] using h

/-- The Weyl relation for the displacement operators. -/
lemma Dop_mul {n : ℕ} (a b : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop a (Dop b x) = ph a b • Dop (a + b) x := by
  have h : (Dop a).toContinuousLinearMap ∘L (Dop b).toContinuousLinearMap =
      ph a b • (Dop (a + b)).toContinuousLinearMap := by
    refine clm_ext fun v u => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, Dop_bv,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine (Dop_apply a (colV b v) u).unique ?_
    refine (Kd_mul a b u v).2.congr_fun fun w => ?_
    exact mul_comm _ _
  exact DFunLike.congr_fun h x

lemma colV_zero {n : ℕ} (w : Fin n → ℕ) : colV (0 : Fin n → ℂ) w = bv w := by
  ext u
  rw [colV_apply, Kd_zero]
  by_cases h : u = w
  · subst h
    simp [bv_apply_self]
  · simp [h, bv_apply_ne h]

lemma Dop_zero {n : ℕ} (x : Hilbert (Fin n → ℕ)) : Dop (0 : Fin n → ℂ) x = x := by
  have h : (Dop (0 : Fin n → ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Hilbert (Fin n → ℕ)) :=
    clm_ext fun v u => by simp [Dop_bv, colV_zero]
  exact DFunLike.congr_fun h x

lemma Dop_neg_cancel {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop (-z) (Dop z x) = x := by
  rw [Dop_mul, ph_neg_self, one_smul, neg_add_cancel, Dop_zero]

/-- The displacement `D(z)` as a unitary of `ℓ²`, with inverse `D(-z)`. -/
def Deq {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  { toLinearEquiv :=
      { toFun := Dop z
        map_add' := (Dop z).map_add
        map_smul' := (Dop z).map_smul
        invFun := Dop (-z)
        left_inv := Dop_neg_cancel z
        right_inv := fun x => by
          have h := Dop_neg_cancel (-z) x
          rwa [neg_neg] at h }
    norm_map' := (Dop z).norm_map }

lemma Deq_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Deq z x = Dop z x := rfl

lemma Deq_symm_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    (Deq z).symm x = Dop (-z) x := rfl

/-! ### The characteristic function -/

/-- The displacement amplitude of the Weyl operator `W(ξ)`. -/
def zetaOf {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => (-(ξ (j, 1) : ℂ) + Complex.I * (ξ (j, 0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The displacement amplitude shifting the mean by `δ`. -/
def zOf {n : ℕ} (δ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => ((δ (j, 0) : ℂ) + Complex.I * (δ (j, 1) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The characteristic function of a nuclear operator is `∑ₖ ⟨rₖ, W(ξ) lₖ⟩`. -/
lemma char_eq {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf A) ξ = ∑' k, inner ℂ (r k) (Dop (zetaOf ξ) (l k)) := by
  have h1 : ∀ u : Fin n → ℕ, HasSum (fun v => matOf A u v * oscillatorWeylKernel ξ v u)
      (matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u) := by
    intro u
    have h := clm_apply_hasSum A (Dop (zetaOf ξ) (bv u)) u
    have h' : matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u = (A (Dop (zetaOf ξ) (bv u))) u := rfl
    rw [h']
    refine h.congr_fun fun v => ?_
    rw [Dop_bv, colV_apply, mul_comm]
    rfl
  unfold oscillatorCharacteristic
  rw [tsum_congr fun u => (h1 u).tsum_eq, (isNuc_trace (isNuc_comp (Deq (zetaOf ξ)) hA)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, Deq_apply]


end
end GaussianLearningKL.Fock
end

section
open GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory BosonicLearn BosonicResources
open scoped Matrix ENNReal
namespace GaussianLearningKL

noncomputable section

def ketOp {I : Type} (ψ : Hilbert I) := (innerSL ℂ ψ).smulRight ψ

def ketSeq {I : Type} (ψ : Hilbert I) (k : ℕ) : Hilbert I := if k=0 then ψ else 0

theorem ket_nuc {I : Type} (ψ : Hilbert I) : IsNuc (ketOp ψ) (ketSeq ψ) (ketSeq ψ) := by
  have hk (k : ℕ) : ‖ketSeq ψ k‖ * ‖ketSeq ψ k‖ = if k=0 then ‖ψ‖*‖ψ‖ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  refine ⟨by simp_rw [hk]; exact (hasSum_ite_eq 0 _).summable, fun x => ?_⟩
  have hx (k : ℕ) : inner ℂ (ketSeq ψ k) x • ketSeq ψ k =
      if k=0 then inner ℂ ψ x • ψ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  simp_rw [hx]
  exact hasSum_ite_eq 0 _

theorem ket_matrix {I : Type} (ψ : Hilbert I) : matOf (ketOp ψ) = rankOne ψ := by
  funext u v
  simp [matOf, ketOp, rankOne, inner_bv_right, mul_comm]

theorem ket_char {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (rankOne ψ) ξ = inner ℂ ψ (Dop (zetaOf ξ) ψ) := by
  rw [← ket_matrix, char_eq (ket_nuc ψ)]
  have h (k : ℕ) : inner ℂ (ketSeq ψ k) (Dop (zetaOf ξ) (ketSeq ψ k)) =
      if k=0 then inner ℂ ψ (Dop (zetaOf ξ) ψ) else 0 := by
    by_cases hn : k=0 <;> simp [ketSeq,hn]
  simp_rw [h]
  simp


end
end GaussianLearningKL
end

section
open GaussianLearningKL.Fock Matrix BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open scoped Matrix
noncomputable section
namespace GaussianUncertainty
abbrev G (n : ℕ) := Fin n ⊕ Fin n
def label (n : ℕ) : (Fin n × Fin 2) ≃ G n where
  toFun a := if a.2=0 then Sum.inl a.1 else Sum.inr a.1
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨a,b⟩; fin_cases b <;> rfl
  right_inv := by rintro (a|a) <;> rfl
def lift {n : ℕ} (u : G n → ℝ) := u ∘ label n
def omega {n : ℕ} (x y : G n → ℝ) := ∑ j, (x (.inl j)*y (.inr j)-x (.inr j)*y (.inl j))
def quad {n : ℕ} (S : Matrix (G n) (G n) ℝ) (u : G n → ℝ) := u ⬝ᵥ S *ᵥ u
def kern {n : ℕ} (S : Matrix (G n) (G n) ℝ) (u v : G n → ℝ) : ℂ :=
  ((-quad S (v-u)/2 : ℝ):ℂ) + Complex.I*(omega u v/2 : ℝ)
theorem char_gauss {n : ℕ} (ρ : State (Occupation (Fin n))) (S : Matrix (G n) (G n) ℝ)
    (hg : IsGaussianState ρ 0 S) (u : G n → ℝ) :
    oscillatorCharacteristic ρ.coefficients (lift u) = Complex.exp ((-quad S u/2 : ℝ):ℂ) := by
  rw [hg.2]
  have hv : varianceForm (fun a b : Fin n × Fin 2 => 2*S (label n a) (label n b)) (lift u) = 2*quad S u := by
    simp only [varianceForm, quad, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [← (label n).sum_comp]
    apply Finset.sum_congr rfl; intro a _
    rw [← (label n).sum_comp]; apply Finset.sum_congr rfl; intro b _
    simp only [lift,Function.comp_apply]; ring
  change Complex.exp (↑(-varianceForm (fun a b => 2*S (label n a) (label n b)) (lift u)/4) + _) = _
  rw [hv]; simp [meanForm]; congr 1; ring

theorem phase_gauss {n : ℕ} (u v : G n → ℝ) :
    ph (-zetaOf (lift u)) (zetaOf (lift v)) = Complex.exp (Complex.I*(omega u v/2 : ℝ)) := by
  unfold ph omega
  rw [← Complex.exp_sum,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,Finset.sum_div,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro j _
  have h2 : (((Real.sqrt 2 : ℝ):ℂ))^2=2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hs : ((Real.sqrt 2 : ℝ):ℂ) ≠ 0 := by norm_cast; positivity
  simp only [zetaOf, Pi.neg_apply, star_neg, star_div₀, star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, lift, Function.comp_apply]
  change _ = Complex.I*(((u (.inl j)*v (.inr j)-u (.inr j)*v (.inl j):ℝ):ℂ)/2)
  have h0 : label n (j,0) = Sum.inl j := rfl
  have h1 : label n (j,1) = Sum.inr j := rfl
  rw [h0,h1]; push_cast; field_simp; ring_nf <;> simp_all <;> ring
end GaussianUncertainty
end
end

section
open GaussianLearningKL GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne IsTraceClass)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory BosonicResources BosonicLearn
open scoped Matrix ENNReal
namespace WeylUnitary
noncomputable section
private def crossOp {I : Type} (ψ φ : Hilbert I) := (innerSL ℂ φ).smulRight ψ

private theorem cross_nuc {I : Type} (ψ φ : Hilbert I) : IsNuc (crossOp ψ φ) (ketSeq ψ) (ketSeq φ) := by
  have hk (k : ℕ) : ‖ketSeq ψ k‖*‖ketSeq φ k‖ = if k=0 then ‖ψ‖*‖φ‖ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  refine ⟨by simp_rw [hk]; exact (hasSum_ite_eq 0 _).summable, fun x => ?_⟩
  have hx (k : ℕ) : inner ℂ (ketSeq φ k) x • ketSeq ψ k = if k=0 then inner ℂ φ x • ψ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  simp_rw [hx]
  exact hasSum_ite_eq 0 _

private theorem cross_char {n : ℕ} (ψ φ : Hilbert (Occupation (Fin n))) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf (crossOp ψ φ)) ξ = inner ℂ φ (Dop (zetaOf ξ) ψ) := by
  rw [char_eq (cross_nuc ψ φ)]
  have h (k : ℕ) : inner ℂ (ketSeq φ k) (Dop (zetaOf ξ) (ketSeq ψ k)) =
      if k=0 then inner ℂ φ (Dop (zetaOf ξ) ψ) else 0 := by
    by_cases hn : k=0 <;> simp [ketSeq,hn]
  simp_rw [h]
  simp

private def mUnit {I : Type} [DecidableEq I] (u v : I) : Matrix I I ℂ :=
  fun a b => if a = u ∧ b = v then 1 else 0

private lemma mUnit_traceClass {I : Type} [DecidableEq I] (u v : I) : IsTraceClass (mUnit u v) := by
  refine ⟨{ left := fun k => if k = 0 then (lp.single 2 u (1 : ℂ) : Hilbert I) else 0
            right := fun k => if k = 0 then (lp.single 2 v (1 : ℂ) : Hilbert I) else 0
            summable := ?_
            coefficients := ?_ }⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk' : k ≠ 0 := by simpa using hk
    simp [hk']
  · intro i j
    rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
    simp only [if_true, mUnit, lp.single_apply]
    by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi, hj]

/-- Pairing against a matrix unit picks out one entry. -/
private lemma mUnit_pairing {I : Type} [DecidableEq I] (X : Matrix I I ℂ) (u v : I) :
    ∑' a, ∑' b, X a b * star (mUnit u v a b) = X u v := by
  rw [tsum_eq_single u, tsum_eq_single v]
  · simp [mUnit]
  · intro b hb
    simp [mUnit, hb]
  · intro a ha
    have h0 : ∀ b, X a b * star (mUnit u v a b) = 0 := fun b => by simp [mUnit, ha]
    rw [tsum_congr h0, tsum_zero]


/-- Every nonzero state vector is cyclic for the multimode Weyl representation. -/
theorem dense_weyl {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (hψ : ψ ≠ 0) :
    Dense (Submodule.span ℂ (Set.range (fun u : (Fin n ⊕ Fin n → ℝ) =>
      Dop (zetaOf (GaussianUncertainty.lift u)) ψ)) : Set (Hilbert (Occupation (Fin n)))) := by
  classical
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro y hy
  change y = 0
  have hx (ξ : Fin n × Fin 2 → ℝ) : inner ℂ y (Dop (zetaOf ξ) ψ) = 0 := by
    apply (Submodule.mem_orthogonal' _ _).mp hy _ (Submodule.subset_span ?_)
    use ξ ∘ (GaussianUncertainty.label n).symm
    simp [GaussianUncertainty.lift,Function.comp_assoc]
  let A := matOf (crossOp ψ y)
  have hA : IsTraceClass A := ⟨expOf (cross_nuc ψ y)⟩
  have hzero (ξ) : oscillatorCharacteristic A ξ = 0 := (cross_char ψ y ξ).trans (hx ξ)
  have he (i j : Occupation (Fin n)) : A i j = 0 := by
    have h := (weyl_parseval A (mUnit i j) hA (mUnit_traceClass i j)).2.2.2.2.2
    simp_rw [hzero,zero_mul] at h
    rw [integral_zero,mUnit_pairing] at h
    apply (mul_eq_zero.mp h.symm).resolve_left
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  obtain ⟨i,hi⟩ : ∃ i, ψ i ≠ 0 := by
    by_contra! hz
    exact hψ (lp.ext (funext hz))
  apply lp.ext
  funext j
  have h := he i j
  have eq : A i j = ψ i * star (y j) := by simp [A,matOf,crossOp,inner_bv_right,mul_comm]
  rw [eq] at h
  exact star_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi)
end
end WeylUnitary
end

section
open scoped InnerProductSpace
namespace WeylUnitary
/-- Two total Hilbert-space vector families with the same Gram kernel are
identified pointwise by a unitary. Indexing and linear dependencies are arbitrary. -/
theorem of_gram {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (v : ι → E) (w : ι → F) (h : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j))
    (hv : Dense (Submodule.span ℂ (Set.range v) : Set E))
    (hw : Dense (Submodule.span ℂ (Set.range w) : Set F)) :
    ∃ T : E ≃ₗᵢ[ℂ] F, ∀ i, T (v i) = w i := by
  let A := Finsupp.linearCombination ℂ v
  let B := Finsupp.linearCombination ℂ w
  let R := LinearEquiv.refl ℂ (ι →₀ ℂ)
  have hA : DenseRange A := by
    rw [← Finsupp.range_linearCombination] at hv
    exact hv
  have hB : DenseRange B := by
    rw [← Finsupp.range_linearCombination] at hw
    exact hw
  have he (c : ι →₀ ℂ) : inner ℂ (A c) (A c) = inner ℂ (B c) (B c) := by
    simp only [A,B,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,h]
  have hn (c : ι →₀ ℂ) : ‖B (R c)‖ = ‖A c‖ := by
    change ‖B c‖ = ‖A c‖
    rw [@norm_eq_sqrt_re_inner ℂ _ _ _ _ (B c), @norm_eq_sqrt_re_inner ℂ _ _ _ _ (A c), he]
  refine ⟨R.extendOfIsometry A B hA hB hn, fun i => ?_⟩
  simpa only [A,B,R,Finsupp.linearCombination_single,one_smul,LinearEquiv.refl_apply] using
    R.extendOfIsometry_eq A B hA hB hn (Finsupp.single i 1)
end WeylUnitary
end

section
open GaussianUncertainty GaussianLearningKL GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne IsDensity)
open QAlgorithms.Papers.Independent.Support50.P14
open Matrix BosonicLearn BosonicResources
open scoped Matrix
noncomputable section
namespace FockLift
abbrev H (n : ℕ) := Hilbert (Occupation (Fin n))
def W {n : ℕ} (u : G n → ℝ) := Dop (zetaOf (lift u))
private lemma zeta_sub {n : ℕ} (x y : G n → ℝ) : -(zetaOf (lift x)) + zetaOf (lift y) = zetaOf (lift (y-x)) := by
  funext j; simp [zetaOf,lift]; ring
private lemma zeta_add {n : ℕ} (x y : G n → ℝ) : zetaOf (lift x) + zetaOf (lift y) = zetaOf (lift (x+y)) := by
  funext j; simp [zetaOf,lift]; ring
private lemma zeta_neg {n : ℕ} (x : G n → ℝ) : zetaOf (lift (-x)) = -zetaOf (lift x) := by
  funext j; simp [zetaOf,lift]; ring
lemma W_mul {n : ℕ} (x y : G n → ℝ) (ψ : H n) :
    W x (W y ψ) = Complex.exp (Complex.I*((-omega x y)/2 : ℝ)) • W (x+y) ψ := by
  unfold W; rw [Dop_mul,zeta_add]
  have h := phase_gauss (-x) y
  rw [zeta_neg,neg_neg] at h
  rw [h]
  have ho : omega (-x) y = -omega x y := by
    unfold omega; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; simp;ring
  rw [ho]

lemma inner_orbit {n : ℕ} (ψ : H n) (ρ : State (Occupation (Fin n))) (hr : ρ.coefficients = rankOne ψ)
    (S : Matrix (G n) (G n) ℝ) (hg : IsGaussianState ρ 0 S) (x y : G n → ℝ) :
    inner ℂ (W x ψ) (W y ψ) = Complex.exp (kern S x y) := by
  change inner ℂ (Deq (zetaOf (lift x)) ψ) (Dop _ ψ) = _
  rw [LinearIsometryEquiv.inner_map_eq_flip, Deq_symm_apply, Dop_mul, zeta_sub,inner_smul_right,
    ← ket_char, ← hr,char_gauss ρ S hg,phase_gauss,← Complex.exp_add]
  unfold kern; rw [add_comm]

lemma quad_congr {n : ℕ} (S A : Matrix (G n) (G n) ℝ) (x : G n → ℝ) :
    quad S (A *ᵥ x) = quad (Aᵀ*S*A) x := by
  unfold quad
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- Covariance congruence and the symplectic form certify equality of all Gram entries. -/
theorem equal_gram {n : ℕ} (ψ φ : H n) (ρ σ : State (Occupation (Fin n)))
    (hr : ρ.coefficients=rankOne ψ) (hs : σ.coefficients=rankOne φ)
    (S T A : Matrix (G n) (G n) ℝ) (hg : IsGaussianState ρ 0 S) (hf : IsGaussianState σ 0 T)
    (hcov : Aᵀ*T*A=S) (hO : ∀ x y, omega (A *ᵥ x) (A *ᵥ y)=omega x y) (x y) :
    inner ℂ (W x ψ) (W y ψ) = inner ℂ (W (A *ᵥ x) φ) (W (A *ᵥ y) φ) := by
  rw [inner_orbit ψ ρ hr S hg,inner_orbit φ σ hs T hf]
  simp [kern,← Matrix.mulVec_sub,quad_congr,hcov,hO]

/-- Matching on a cyclic vector's orbit then intertwines the Weyl operators everywhere. -/
theorem intertwine {n : ℕ} (ψ φ : H n) (A : Matrix (G n) (G n) ℝ) (U : H n ≃ₗᵢ[ℂ] H n)
    (hO : ∀ x y, omega (A *ᵥ x) (A *ᵥ y)=omega x y)
    (hd : Dense (Submodule.span ℂ (Set.range (fun x => W x ψ)) : Set (H n)))
    (hu : ∀ x, U (W x ψ) = W (A *ᵥ x) φ) (x : G n → ℝ) (f : H n) :
    U (W x f) = W (A *ᵥ x) (U f) := by
  let L := (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L (W x).toContinuousLinearMap)
  let R := (W (A *ᵥ x)).toContinuousLinearMap ∘L U.toContinuousLinearEquiv.toContinuousLinearMap
  apply DFunLike.congr_fun (show L = R from ?_) f
  apply ContinuousLinearMap.ext_on (s := Set.range (fun x => W x ψ)) hd
  rintro _ ⟨y,rfl⟩
  change U (W x (W y ψ)) = W _ (U (W y ψ))
  rw [W_mul,map_smul,hu,hu,W_mul,hO,Matrix.mulVec_add]
theorem implement {n : ℕ} (ψ φ : H n) (ρ σ : State (Occupation (Fin n)))
    (hψ : ψ ≠ 0) (hφ : φ ≠ 0) (hr : ρ.coefficients=rankOne ψ) (hs : σ.coefficients=rankOne φ)
    (S T A : Matrix (G n) (G n) ℝ) (hg : IsGaussianState ρ 0 S) (hf : IsGaussianState σ 0 T)
    (hcov : Aᵀ*T*A=S) (hO : ∀ x y, omega (A *ᵥ x) (A *ᵥ y)=omega x y)
    (hA : Function.Surjective A.mulVec) :
    ∃ U : H n ≃ₗᵢ[ℂ] H n, ∀ x f, U (W x f) = W (A *ᵥ x) (U f) := by
  have hd := WeylUnitary.dense_weyl ψ hψ
  have he : Set.range (fun x => W (A *ᵥ x) φ) = Set.range (fun x => W x φ) := by
    ext f; constructor
    · rintro ⟨x,rfl⟩; exact ⟨A *ᵥ x,rfl⟩
    · rintro ⟨y,rfl⟩; obtain ⟨x,rfl⟩ := hA y; exact ⟨x,rfl⟩
  obtain ⟨U,hU⟩ := WeylUnitary.of_gram _ _ (equal_gram ψ φ ρ σ hr hs S T A hg hf hcov hO)
    hd (by rw [he]; exact WeylUnitary.dense_weyl φ hφ)
  exact ⟨U,intertwine ψ φ A U hO hd hU⟩
end FockLift
end
end

section
open GaussianUncertainty GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize rankOne IsDensity)
open QAlgorithms.Papers.Independent.Support50.P14
open Matrix BosonicLearn BosonicResources
open scoped Matrix ENNReal
noncomputable section
namespace FockLift
private lemma traceSize_conj_le {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    (A : Hilbert I →L[ℂ] Hilbert I) :
    traceSize (matOf ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I))) ≤ traceSize (matOf A) := by
  refine le_iInf fun e => ?_
  have h := isNuc_conj V (isNuc_of_exp A e)
  refine (iInf_le _ (expOf h)).trans (le_of_eq ?_)
  simp [expOf]

private lemma traceSize_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    (A : Hilbert I →L[ℂ] Hilbert I) :
    traceSize (matOf ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I))) = traceSize (matOf A) := by
  refine le_antisymm (traceSize_conj_le V A) ?_
  have h := traceSize_conj_le V.symm ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I))
  have h2 : (V.symm : Hilbert I →L[ℂ] Hilbert I) ∘L ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I)) ∘L (V.symm.symm : Hilbert I →L[ℂ] Hilbert I) = A := by
    ext x
    simp
  rwa [h2] at h

private lemma matOf_sub {I : Type} (A B : Hilbert I →L[ℂ] Hilbert I) :
    matOf (A - B) = matOf A - matOf B := by
  funext u v
  simp [matOf]

theorem variance_lift {n : ℕ} (S : Matrix (G n) (G n) ℝ) (u : G n → ℝ) : varianceForm (fun a b : Fin n × Fin 2 => 2*S (label n a) (label n b)) (lift u) = 2*quad S u := by
    simp only [varianceForm, quad, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [← (label n).sum_comp]
    apply Finset.sum_congr rfl; intro a _
    rw [← (label n).sum_comp]; apply Finset.sum_congr rfl; intro b _
    simp only [lift,Function.comp_apply]; ring

theorem mean_lift {n : ℕ} (μ u : G n → ℝ) : meanForm (lift μ) (lift u) = u ⬝ᵥ μ := by
  unfold meanForm dotProduct
  exact (label n).sum_comp (fun i => u i * μ i)

theorem grouped_characterization {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : G n → ℝ) (S : Matrix (G n) (G n) ℝ)
    (hs : Sᵀ = S) :
    IsGaussianState ρ μ S ↔ ∀ u : G n → ℝ, oscillatorCharacteristic ρ.coefficients (lift u) =
      Complex.exp (((-quad S u/2:ℝ):ℂ) + Complex.I * ((u ⬝ᵥ μ : ℝ):ℂ)) := by
  have e (u) : -varianceForm (fun a b => 2*S (label n a) (label n b)) (lift u) /4 = -quad S u / 2 := by rw [variance_lift];ring
  constructor
  · intro hg u
    rw [hg.2]
    change Complex.exp (↑(-varianceForm (fun a b => 2*S (label n a) (label n b)) (lift u)/4) + Complex.I*(meanForm (lift μ) (lift u):ℂ)) = _
    rw [e,mean_lift]
  · intro hg
    apply gaussianAt_of_characteristic
    · ext i j; exact congrArg (2*·) (congrFun (congrFun hs (label n i)) (label n j))
    · intro ξ
      let u : G n → ℝ := ξ ∘ (label n).symm
      have hu : ξ = lift u := by funext i; simp [u,lift]
      rw [hu,hg]
      change _ = Complex.exp (↑(-varianceForm (fun a b => 2*S (label n a) (label n b)) (lift u)/4) + Complex.I*(meanForm (lift μ) (lift u):ℂ))
      rw [e,mean_lift]

private theorem transported_gauss {n : ℕ} (ρ σ : State (Occupation (Fin n))) (μ : G n → ℝ) (S A : Matrix (G n) (G n) ℝ)
    (hρ : IsGaussianState ρ μ S)
    (h : ∀ u, oscillatorCharacteristic σ.coefficients (lift u) = oscillatorCharacteristic ρ.coefficients (lift (A *ᵥ u))) :
    IsGaussianState σ (Aᵀ *ᵥ μ) (Aᵀ*S*A) := by
  have hs : Sᵀ=S := (gaussian_overlap ρ ρ μ μ S S hρ hρ).1.isHermitian.eq
  apply (grouped_characterization _ _ _ (by simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hs,Matrix.mul_assoc])).2
  intro u; rw [h,(grouped_characterization _ _ _ hs).1 hρ, quad_congr,Matrix.dotProduct_transpose_mulVec, dotProduct_comm μ]

theorem transport_pair {n : ℕ} (U : H n ≃ₗᵢ[ℂ] H n) (A : Matrix (G n) (G n) ℝ)
    (hU : ∀ x f, U (W x f) = W (A *ᵥ x) (U f)) (ρ σ : State (Occupation (Fin n))) (μ ν : G n → ℝ)
    (S T : Matrix (G n) (G n) ℝ) (hρ : IsGaussianState ρ μ S) (hσ : IsGaussianState σ ν T) :
    ∃ ρ' σ' : State (Occupation (Fin n)), IsGaussianState ρ' (Aᵀ *ᵥ μ) (Aᵀ*S*A) ∧
      IsGaussianState σ' (Aᵀ *ᵥ ν) (Aᵀ*T*A) ∧ traceDist σ'.coefficients ρ'.coefficients = traceDist σ.coefficients ρ.coefficients := by
  obtain ⟨R,l,r,hn,hr⟩ := exists_op ρ.coefficients ρ.density.1
  obtain ⟨D,v,w,hq,hd⟩ := exists_op σ.coefficients σ.density.1
  let conj (K : H n →L[ℂ] H n) := (U.symm : H n →L[ℂ] H n) ∘L K ∘L (U.symm.symm : H n →L[ℂ] H n)
  have HC (K : H n →L[ℂ] H n) (l r : ℕ → H n) (hK : IsNuc K l r) (u) :
      oscillatorCharacteristic (matOf (conj K)) (lift u) = oscillatorCharacteristic (matOf K) (lift (A *ᵥ u)) := by
    unfold conj; rw [char_eq (isNuc_conj U.symm hK),char_eq hK]
    apply tsum_congr; intro k; rw [LinearIsometryEquiv.inner_map_eq_flip]
    change inner ℂ (r k) (U (W u (U.symm (l k)))) = _
    rw [hU, U.apply_symm_apply]; rfl
  refine ⟨⟨_,density_conj U.symm hn (hr ▸ ρ.density)⟩,⟨_,density_conj U.symm hq (hd ▸ σ.density)⟩,?_,?_,?_⟩
  · apply transported_gauss ρ _ μ S A hρ; intro u; exact (HC R l r hn u).trans (congrArg (fun X => oscillatorCharacteristic X _) hr)
  · apply transported_gauss σ _ ν T A hσ; intro u; exact (HC D v w hq u).trans (congrArg (fun X => oscillatorCharacteristic X _) hd)
  · unfold traceDist
    change traceSize (matOf (conj D) - matOf (conj R))/2 = _
    rw [← hd,← hr,← matOf_sub,← matOf_sub,← traceSize_conj U.symm (D-R)]
    congr 2; ext z; simp [conj]
end FockLift
end
end
section
open BosonicLearn BosonicResources Matrix GaussianUncertainty
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix MatrixOrder ENNReal
noncomputable section
namespace FockLift
theorem inverse_quad_congr {d : Type} [Fintype d] [DecidableEq d] (S A : Matrix d d ℝ) (hA : IsUnit A) (x : d → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ*S*A)⁻¹ *ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ S⁻¹ *ᵥ x := by
  have hD : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hDt : IsUnit Aᵀ.det := by simpa using hD
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec x Aᵀ⁻¹ Aᵀ, Matrix.nonsing_inv_mul _ hDt,Matrix.one_mulVec,dotProduct_comm,
    Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hD,Matrix.one_mulVec]

end FockLift
end
end

namespace AgnGaussTomo.Metric
open Matrix
open scoped Matrix MatrixOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev M (ι : Type) := Matrix ι ι ℝ

omit [DecidableEq ι] in
private lemma conj_le (R : M ι) {A B : M ι} (h : A ≤ B) : Rᵀ*A*R ≤ Rᵀ*B*R := by
  apply le_iff.mpr
  simpa only [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul] using
    (le_iff.mp h).conjTranspose_mul_mul_same R

private lemma pd_sqrt {V : M ι} (h : V.PosDef) : (CFC.sqrt V).PosDef :=
  isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt V h.isStrictlyPositive)

private lemma left_inv {A : M ι} (h : IsUnit A) : A⁻¹*A=1 :=
  nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp h)

private lemma right_inv {A : M ι} (h : IsUnit A) : A*A⁻¹=1 :=
  mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp h)

private lemma pd_conj {A B : M ι} (h : A.PosDef) (hB : IsUnit B) : (Bᵀ*A*B).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same (B:=B) (mulVec_injective_of_isUnit hB)

/-- The absolute value of the whitened symplectic form gives a pure covariance below V. -/
theorem pure_minorant (V O : M ι) (hV : V.PosDef) (hOt : Oᵀ = -O) (hO : O * O = -1)
    (hphys : Oᵀ*V⁻¹*O ≤ V) : ∃ P : M ι, P.PosDef ∧ P ≤ V ∧ P*O*P=O := by
  let R := CFC.sqrt V
  let B := R⁻¹
  have hR : R.PosDef := pd_sqrt hV
  have hB : B.PosDef := hR.inv
  have tR : Rᵀ=R := hR.isHermitian.eq
  have tB : Bᵀ=B := hB.isHermitian.eq
  have rB : R*B=1 := right_inv hR.isUnit
  have bR : B*R=1 := left_inv hR.isUnit
  have rR : R*R=V := CFC.sqrt_mul_sqrt_self _ hV.posSemidef.nonneg
  have bB : B*B=V⁻¹ := by rw [← rR,Matrix.mul_inv_rev]
  let K := B*O*B
  have tK : Kᵀ = -K := by simp only [K,transpose_mul,tB,hOt,mul_neg,neg_mul,mul_assoc]
  have uO : IsUnit O := ⟨⟨O,-O,by rw [mul_neg,hO,neg_neg],by rw [neg_mul,hO,neg_neg]⟩,rfl⟩
  have uK : IsUnit K := (hB.isUnit.mul uO).mul hB.isUnit
  have hQ : (Kᵀ*K).PosDef := by simpa using pd_conj (A:=(1:M ι)) PosDef.one uK
  let H := CFC.sqrt (Kᵀ*K)
  have hH : H.PosDef := pd_sqrt hQ
  have sqH : H*H=Kᵀ*K := CFC.sqrt_mul_sqrt_self _ hQ.posSemidef.nonneg
  have cKH : Commute H K := by
    have c : Commute (Kᵀ*K) K := by rw [tK]; change (-K*K)*K=K*(-K*K); noncomm_ring
    simpa only [H,CFC.sqrt_eq_cfc] using c.cfc_nnreal NNReal.sqrt
  have qeq : Kᵀ*K = B*(Oᵀ*V⁻¹*O)*B := by
    simp only [K,transpose_mul,tB,← bB,mul_assoc]
  have hlim : Kᵀ*K ≤ 1 := by
    have h := conj_le B hphys
    rw [tB,← qeq,← rR,← mul_assoc B R,bR,one_mul,rB] at h
    exact h
  have hHI : H ≤ 1 := by
    have k1 := le_iff.mp hlim
    have k2 := PosSemidef.conjTranspose_mul_mul_same (PosSemidef.one (n := ι) (R := ℝ)) (1-H)
    rw [conjTranspose_sub,conjTranspose_one,hH.isHermitian.eq,mul_one] at k2
    have he : 1-H = (1/2:ℝ) • ((1-Kᵀ*K)+(1-H)*(1-H)) := by
      simp only [← sqH,sub_mul,mul_sub,mul_one,one_mul]; module
    exact le_iff.mpr (he ▸ (k1.add k2).smul (by norm_num : (0:ℝ)≤1/2))
  have hlim2 := conj_le R hHI
  rw [tR,mul_one,rR] at hlim2
  refine ⟨R*H*R,by simpa only [tR] using pd_conj hH hR.isUnit,hlim2,?_⟩
  let L := R*O*R
  have kL : K*L = -1 := by
    calc K*L = B*(O*(B*R)*O)*R := by dsimp only [K,L]; noncomm_ring
         _ = -1 := by rw [bR,mul_one,hO,mul_neg,mul_one,neg_mul,bR]
  have lk : L*K = -1 := by
    calc L*K = R*(O*(R*B)*O)*B := by dsimp only [K,L]; noncomm_ring
         _ = -1 := by rw [rB,mul_one,hO,mul_neg,mul_one,neg_mul,rB]
  have hL : L = -K⁻¹ := by
    calc L = (K⁻¹*K)*L := by rw [left_inv uK,one_mul]
         _ = -K⁻¹ := by rw [mul_assoc,kL,mul_neg,mul_one]
  have cHL : H*L=L*H := by
    rw [hL,mul_neg,neg_mul]; congr 1
    calc H*K⁻¹ = (K⁻¹*K)*H*K⁻¹ := by rw [left_inv uK,one_mul]
         _ = K⁻¹*(H*K)*K⁻¹ := by rw [cKH.eq]; noncomm_ring
         _ = K⁻¹*H := by simp only [mul_assoc,right_inv uK,mul_one]
  calc (R*H*R)*O*(R*H*R) = R*(H*L*H)*R := by dsimp only [L]; noncomm_ring
       _ = R*K*R := by rw [cHL,mul_assoc L,sqH,tK,neg_mul,mul_neg,← mul_assoc,lk,neg_one_mul,neg_neg]
       _ = O := by change R*(B*O*B)*R=O; simp only [← mul_assoc,rB,one_mul]; rw [mul_assoc,bR,mul_one]

/-- The positive square root of a positive symplectic covariance is symplectic. -/
private lemma sqrt_symplectic (P O : M ι) (hp : P.PosDef) (hOt : Oᵀ = -O) (hO : O*O = -1)
    (hP : P*O*P=O) : CFC.sqrt P*O*CFC.sqrt P=O := by
  let R := CFC.sqrt P
  have hR : R.PosDef := pd_sqrt hp
  have rR : R*R=P := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have h1 : Oᵀ*O=1 := by rw [hOt,neg_mul,hO,neg_neg]
  have h2 : O*Oᵀ=1 := by rw [hOt,mul_neg,hO,neg_neg]
  have h0 : Oᵀ*P*O=P⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    calc (Oᵀ*P*O)*P = Oᵀ*(P*O*P) := by noncomm_ring
         _ = 1 := by rw [hP,h1]
  have hRT : Oᵀ*R*O = R⁻¹ := by
    have h : (Oᵀ*R*O)*(Oᵀ*R*O)=P⁻¹ := by
      calc _ = Oᵀ*(R*(O*Oᵀ)*R)*O := by noncomm_ring
           _ = _ := by rw [h2,mul_one,rR,h0]
    have h' : R⁻¹*R⁻¹=P⁻¹ := by rw [← rR,Matrix.mul_inv_rev]
    have hpO := hR.posSemidef.conjTranspose_mul_mul_same O
    rw [conjTranspose_eq_transpose_of_trivial] at hpO
    exact (CFC.sqrt_unique h hpO.nonneg).symm.trans (CFC.sqrt_unique h' hR.inv.posSemidef.nonneg)
  calc R*O*R = O*(Oᵀ*R*O)*R := by simp only [← mul_assoc,h2,one_mul]
       _ = O := by rw [hRT,mul_assoc,left_inv hR.isUnit,mul_one]

end
end AgnGaussTomo.Metric

open GaussianUncertainty BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix MatrixOrder ENNReal
namespace AgnGaussTomo.Metric
noncomputable section

private def formJ (n : ℕ) : M (G n) := fromBlocks 0 (1:Matrix (Fin n) (Fin n) ℝ) (-1) 0

private lemma omega_form {n : ℕ} (x y : G n → ℝ) : omega x y = x ⬝ᵥ ((formJ n) *ᵥ y) := by
  simp [omega, formJ, Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Finset.sum_sub_distrib, Matrix.one_apply, sub_eq_add_neg, Finset.sum_add_distrib]

private theorem whitening {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : G n → ℝ)
    (S : M (G n)) (h : IsGaussianState ρ μ S) :
    ∃ (A : M (G n)) (U : FockLift.H n ≃ₗᵢ[ℂ] FockLift.H n), IsUnit A ∧
      (1/2:ℝ) • (1 : M (G n)) ≤ Aᵀ*S*A ∧
      ∀ x f, U (FockLift.W x f) = FockLift.W (A *ᵥ x) (U f) := by
  let O := formJ n
  let V := (2:ℝ) • S
  have hS := (gaussian_overlap ρ ρ μ μ S S h h).1
  have hV : V.PosDef := hS.smul (by norm_num)
  have jneg : O = -Matrix.J (Fin n) ℝ := by simp [O,formJ,Matrix.J,fromBlocks_neg]
  have tO : Oᵀ = -O := by rw [jneg,transpose_neg,J_transpose]
  have sqO : O*O = -1 := by rw [jneg,neg_mul_neg,J_squared]
  have hs : (1/4:ℝ) • (Oᵀ*S⁻¹*O) ≤ S := le_iff.mpr (gaussian_covariance_uncertainty ρ μ S h)
  have hinv : V⁻¹ = (1/2:ℝ) • S⁻¹ := by
    let _ : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
    rw [show V=(2:ℝ) • S from rfl, Matrix.inv_smul _ _ (S.isUnit_iff_isUnit_det.mp hS.isUnit),invOf_eq_inv]; norm_num
  have hphys : Oᵀ*V⁻¹*O ≤ V := by
    rw [hinv,Matrix.mul_smul,Matrix.smul_mul]
    simpa only [smul_smul,show (2:ℝ)*(1/4) = 1/2 by norm_num] using
      (smul_le_smul_of_nonneg_left hs (show (0:ℝ) ≤ 2 by norm_num))
  obtain ⟨P,hP,hPV,sP⟩ := pure_minorant V O hV tO sqO hphys
  let R := CFC.sqrt P
  let A := R⁻¹
  have hR : R.PosDef := pd_sqrt hP
  have hA : A.PosDef := hR.inv
  have ta : Aᵀ=A := hA.isHermitian.eq
  have ar : A*R=1 := left_inv hR.isUnit
  have ra : R*A=1 := right_inv hR.isUnit
  have rr : R*R=P := CFC.sqrt_mul_sqrt_self _ hP.posSemidef.nonneg
  have unitP : Aᵀ*P*A=1 := by rw [ta,← rr,← mul_assoc A R,ar,one_mul,ra]
  have sR : R*O*R=O := sqrt_symplectic P O hP tO sqO sP
  have sA : Aᵀ*O*A=O := by
    rw [ta]; calc A*O*A = A*(R*O*R)*A := by rw [sR]
                   _ = (A*R)*O*(R*A) := by noncomm_ring
                   _ = O := by rw [ar,ra,one_mul,mul_one]
  let I₀ := (1/2:ℝ) • (1 : M (G n))
  let Q := (1/2:ℝ) • P
  have hQ : Q.PosDef := hP.smul (by norm_num)
  obtain ⟨σ,hσ,φ,hφ,hgσ⟩ := pure_covariance_realization Q hQ (by
    change Q*O*Q=(1/4:ℝ) • O
    simp only [Q,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sP]; norm_num)
  obtain ⟨τ,hτ,ψ,hψ,hgτ⟩ := pure_covariance_realization I₀ (PosDef.one.smul (by norm_num)) (by
    change I₀*O*I₀=(1/4:ℝ) • O
    simp [I₀,smul_smul]; norm_num)
  have normQ : Aᵀ*Q*A=I₀ := by rw [show Q=(1/2:ℝ) • P from rfl,Matrix.mul_smul,Matrix.smul_mul,unitP]
  have symplectic_form (x y : G n → ℝ) : omega (A *ᵥ x) (A *ᵥ y)=omega x y := by
    rw [omega_form,omega_form]
    change (A *ᵥ x) ⬝ᵥ (O *ᵥ (A *ᵥ y)) = x ⬝ᵥ (O *ᵥ y)
    rw [dotProduct_comm,← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec,sA, dotProduct_comm]
  obtain ⟨U,hu⟩ := FockLift.implement ψ φ τ σ (by intro hz; simp [hz] at hψ)
    (by intro hz; simp [hz] at hφ) hgτ hgσ I₀ Q A hτ hσ normQ symplectic_form
    (Matrix.mulVec_surjective_iff_isUnit.mpr hA.isUnit)
  have qS : Q ≤ S := by
    have hs' := smul_le_smul_of_nonneg_left hPV (show (0:ℝ) ≤ 1/2 by norm_num)
    simpa only [Q,V,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] using hs'
  exact ⟨A,U,hA.isUnit,by simpa only [normQ] using conj_le A qS,hu⟩

private lemma inverse_trace_congr {ι : Type} [Fintype ι] [DecidableEq ι] {A S D : M ι} (ha : IsUnit A) :
    ((Aᵀ*S*A)⁻¹*(Aᵀ*D*A)).trace = (S⁻¹*D).trace := by
  have ht : IsUnit Aᵀ := (Aᵀ.isUnit_iff_isUnit_det).mpr (by simpa using (A.isUnit_iff_isUnit_det.mp ha))
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  calc (A⁻¹*(S⁻¹*Aᵀ⁻¹)*(Aᵀ*D*A)).trace = (A⁻¹*(S⁻¹*(Aᵀ⁻¹*Aᵀ)*D)*A).trace := by congr 1; noncomm_ring
       _ = (S⁻¹*D).trace := by rw [left_inv ht,mul_one,trace_mul_cycle, right_inv ha,one_mul]

/-- A one-sided covariance perturbation and arbitrary displacement, for any physical Gaussian covariance. -/
theorem _root_.solution {n : ℕ}
    (ρ σ : State (Occupation (Fin n))) (μ ν : Fin n ⊕ Fin n → ℝ)
    (S T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hρ : IsGaussianState ρ μ S) (hσ : IsGaussianState σ ν T) (hT : (T-S).PosSemidef) :
    traceDist σ.coefficients ρ.coefficients ≤
      ENNReal.ofReal (2*(S⁻¹*(T-S)).trace) +
      ENNReal.ofReal (Real.sqrt ((ν-μ) ⬝ᵥ (S⁻¹ *ᵥ (ν-μ))) / Real.sqrt 2) := by
  obtain ⟨A,U,hA,hclass,hU⟩ := whitening ρ μ S hρ
  obtain ⟨ρ',σ',hr,hs,hd⟩ := FockLift.transport_pair U A hU ρ σ μ ν S T hρ hσ
  let C := Aᵀ*S*A
  let D := Aᵀ*T*A
  let m := Aᵀ *ᵥ μ
  let p := Aᵀ *ᵥ ν
  have hC : (C-(1/2:ℝ) • 1).PosSemidef := le_iff.mp hclass
  have subeq : D-C=Aᵀ*(T-S)*A := by simp only [D,C,mul_sub,sub_mul]
  have hD : (D-C).PosSemidef := by rw [subeq]; simpa only [conjTranspose_eq_transpose_of_trivial] using hT.conjTranspose_mul_mul_same A
  obtain ⟨τ,hτ⟩ := gaussianState_exists_of_le ρ' m C hr p C (by rw [sub_self]; exact PosSemidef.zero)
  have cov := cov_perturbation_classical τ σ' p C D hC hD hτ hs
  have mean := lemma_18_classical ρ' τ m p C hC hr hτ
  have mv : p-m=Aᵀ *ᵥ (ν-μ) := (Matrix.mulVec_sub _ _ _).symm
  have eq1 : (C⁻¹*(D-C)).trace=(S⁻¹*(T-S)).trace := by rw [subeq]; exact inverse_trace_congr hA
  rw [eq1] at cov
  rw [mv,FockLift.inverse_quad_congr S A hA] at mean
  rw [← hd]
  exact (traceDist_triangle σ'.coefficients τ.coefficients ρ'.coefficients).trans (add_le_add cov mean)

end
end AgnGaussTomo.Metric
