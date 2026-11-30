-- Prove2me | solution 1 for BosonicResources.nonadaptive_one_mode_upper
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T18:49:44.796658+00:00
-- url     : https://prove2.me/submissions/6a4f8e69-4dce-4312-9724-71d6323f1853

import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_8d.hex_75.Def_BosonicResources_NonadaptiveGaussianScheme
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Mathlib
import Theorems.hex_f6.hex_bc.Thm_BosonicLearn_cov_perturbation_classical
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_7d.hex_8e.Thm_BosonicLearn_fockPOVM_of_effect
import Theorems.hex_66.hex_8b.Thm_BosonicLearn_gaussianAt_of_characteristic
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Theorems.hex_0f.hex_6b.Thm_BosonicLearn_gaussian_sample_concentration
import Theorems.hex_c1.hex_a8.Thm_BosonicLearn_isDensity_of_posSemidef
import Theorems.hex_19.hex_77.Thm_BosonicLearn_lemma_18_classical
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Theorems.hex_e5.hex_ad.Thm_BosonicLearn_vacuum_isGaussianState
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval
import Theorems.hex_8e.hex_48.Thm_LogLogJam_Supplement_squeezed_fock_realization
import Theorems.hex_b7.hex_25.Thm_LogLogJam_lemma_4_8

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

/-!
# Classical Gaussian mixing of displaced states

Route: write `ρ = matOf A` for a nuclear operator `A = ∑ₖ |lₖ⟩⟨rₖ|`; for `x ∈ ℝ²ⁿ` the displaced
array is `matOf (D_x A D_x⁻¹)` (`cj A x`), a density with characteristic function
`e^{i ξ·x} χ_ρ(ξ)`. Its entries are measurable in `x` (limits of finite sums of continuous
functions) and bounded by `‖A‖`. The mixture `ρ'_{uv} = ∫ (ρ_x)_{uv} dγ(x)` over a probability
measure `γ` is a density by `isDensity_of_posSemidef`, and exchanging `∫ dγ` with the two series
of the Weyl pairing (`fubini_bdd`, with bounds uniform in `x`) gives
`χ_{ρ'}(ξ) = (∫ e^{i ξ·x} dγ) χ_ρ(ξ)`. For `γ = N(m, T)` the integral is the Gaussian
characteristic function (`charFun_multivariateGaussian`).
-/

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

lemma phase_alg (a a' c c' s : ℂ) (hs : s * s = 2) :
    (a / s * (c' / s) - a' / s * (c / s)) / 2 +
      (-(c / s) * (a' / s + c' / s) - -(c' / s) * (a / s + c / s)) / 2 = (a * c' - a' * c) / 2 := by
  have h : ∀ x y : ℂ, x / s * (y / s) = x * y / 2 := fun x y => by rw [div_mul_div_comm, hs]
  rw [show -(c / s) * (a' / s + c' / s) = -(c / s * (a' / s)) - c / s * (c' / s) by ring,
    show -(c' / s) * (a / s + c / s) = -(c' / s * (a / s)) - c' / s * (c / s) by ring,
    h, h, h, h, h, h]
  ring

lemma phase_eq {n : ℕ} (δ ξ : Fin n × Fin 2 → ℝ) :
    ph (zetaOf ξ) (zOf δ) * ph (-zOf δ) (zetaOf ξ + zOf δ) =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold ph meanForm
  rw [← Finset.prod_mul_distrib, Fintype.sum_prod_type]
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_add, Fin.sum_univ_two]
  congr 1
  simp only [zetaOf, zOf, Pi.neg_apply, Pi.add_apply, Complex.star_def, map_div₀, map_add, map_mul,
    map_neg, Complex.conj_ofReal, Complex.conj_I]
  rw [phase_alg _ _ _ _ _ hs]
  ring

/-- The characteristic function of the displaced operator. -/
lemma char_conj {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic
        (matOf (((Deq (zOf δ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
          Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)) ∘L A ∘L
          (((Deq (zOf δ)).symm : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
          Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)))) ξ =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) * oscillatorCharacteristic (matOf A) ξ := by
  rw [char_eq (isNuc_conj (Deq (zOf δ)) hA), char_eq hA, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h : (Deq (zOf δ)).symm (Dop (zetaOf ξ) (Deq (zOf δ) (l k))) =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) • Dop (zetaOf ξ) (l k) := by
    rw [Deq_symm_apply, Deq_apply, Dop_mul (zetaOf ξ), map_smul, Dop_mul, smul_smul, phase_eq,
      neg_add_cancel_comm_assoc]
  rw [LinearIsometryEquiv.inner_map_eq_flip, h, inner_smul_right]


/-! ### Uniform bounds -/

def cj {n : ℕ} (A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (δ : Fin n × Fin 2 → ℝ) : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ) :=
  ((Deq (zOf δ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
    Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)) ∘L A ∘L
    (((Deq (zOf δ)).symm : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
      Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))

lemma cj_density {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (hd : IsDensity (matOf A))
    (δ : Fin n × Fin 2 → ℝ) : IsDensity (matOf (cj A δ)) :=
  density_conj (Deq (zOf δ)) hA hd

lemma cj_char {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf (cj A δ)) ξ =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) * oscillatorCharacteristic (matOf A) ξ :=
  char_conj hA δ ξ


end
end GaussianLearningKL.Fock

end

namespace VerifiedOneModeUncertainty



section

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass NuclearExpansion)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal ComplexOrder
open Filter Topology

noncomputable section
namespace GaussianUncertainty

/-! ### Elementary consequences of positivity of the finite quadratic forms -/

/-- All finite quadratic forms of `X` are real and non-negative, the diagonal is summable with sum `1`. -/
private structure PsdTr {I : Type} (X : Matrix I I ℂ) : Prop where
  psd : ∀ (s : Finset I) (z : I → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re
  summ : Summable (fun i => (X i i).re)
  tr : ∑' i, (X i i).re = 1

private lemma psd_diag_im {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I) :
    (X i i).im = 0 := by
  have h1 := (h.psd {i} (Pi.single i 1)).1
  simpa using h1

private lemma psd_diag_nonneg {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I) :
    0 ≤ (X i i).re := by
  have h1 := (h.psd {i} (Pi.single i 1)).2
  simpa using h1

/-- `X` is Hermitian: polarize the reality of the quadratic forms on `{i, j}`. -/
private lemma psd_herm {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i j : I) :
    X j i = star (X i j) := by
  by_cases hij : i = j
  · subst hij
    exact (Complex.conj_eq_iff_im.mpr (psd_diag_im h i)).symm
  · have hji : j ≠ i := fun h => hij h.symm
    have hii := psd_diag_im h i
    have hjj := psd_diag_im h j
    have h1 := (h.psd {i, j} (fun k => if k = i then 1 else if k = j then 1 else 0)).1
    have h2 := (h.psd {i, j} (fun k => if k = i then 1 else if k = j then Complex.I else 0)).1
    simp [Finset.sum_pair hij, hji] at h1 h2
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith

/-- The two-point Cauchy–Schwarz inequality `|X i j|² ≤ X i i * X j j`. -/
private lemma psd_cs {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i j : I) :
    ‖X i j‖ ^ 2 ≤ (X i i).re * (X j j).re := by
  by_cases hij : i = j
  · subst hij
    have him := psd_diag_im h i
    have : ‖X i i‖ ^ 2 = (X i i).re * (X i i).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
      ring
    rw [this]
  · have hji : j ≠ i := fun h => hij h.symm
    have ha := psd_diag_nonneg h i
    have hc := psd_diag_nonneg h j
    have hai := psd_diag_im h i
    have hci := psd_diag_im h j
    have hh := psd_herm h i j
    set a := (X i i).re with ha_def
    set c := (X j j).re with hc_def
    set t := ‖X i j‖ ^ 2 with ht_def
    have ht : 0 ≤ t := by positivity
    -- the quadratic form at `z i = X i j`, `z j = -l`
    have key : ∀ l : ℝ, 0 ≤ t * a - 2 * l * t + l ^ 2 * c := by
      intro l
      have h1 := (h.psd {i, j} (fun k => if k = i then X i j else if k = j then -(l : ℂ) else 0)).2
      rw [Finset.sum_pair hij, Finset.sum_pair hij, Finset.sum_pair hij] at h1
      simp only [if_true, hji, if_false, hh] at h1
      have e : (star (X i j) * X i i * X i j + star (X i j) * X i j * -(l : ℂ) +
          (star (-(l : ℂ)) * star (X i j) * X i j + star (-(l : ℂ)) * X j j * -(l : ℂ))).re =
          t * a - 2 * l * t + l ^ 2 * c := by
        have e1 : star (X i j) * X i j = ((t : ℝ) : ℂ) := by
          rw [ht_def, Complex.star_def, Complex.conj_mul']
          push_cast
          rfl
        have e2 : X i i = ((a : ℝ) : ℂ) := Complex.ext rfl (by simpa using hai)
        have e3 : X j j = ((c : ℝ) : ℂ) := Complex.ext rfl (by simpa using hci)
        have e4 : star (X i j) * X i i * X i j = ((t * a : ℝ) : ℂ) := by
          rw [mul_right_comm, e1, e2]
          push_cast
          ring
        rw [e4, e1, mul_assoc (star (-(l : ℂ))), e1, e3]
        simp
        ring
      rw [e] at h1
      exact h1
    rcases ha.eq_or_lt with ha0 | hapos
    · -- `a = 0`
      rw [← ha0, zero_mul]
      by_contra hcon
      rw [not_le] at hcon
      have h1 := key (t / (c + 1))
      rw [← ha0] at h1
      have hc1 : 0 < c + 1 := by linarith
      have h2 : t * 0 - 2 * (t / (c + 1)) * t + (t / (c + 1)) ^ 2 * c =
          -(t ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
        field_simp
        ring
      rw [h2] at h1
      have h3 : -(t ^ 2 * (c + 2)) / (c + 1) ^ 2 < 0 := by
        apply div_neg_of_neg_of_pos
        · have : 0 < t ^ 2 * (c + 2) := by positivity
          linarith
        · positivity
      linarith
    · have h1 := key a
      have h2 : t * a - 2 * a * t + a ^ 2 * c = a * (a * c - t) := by ring
      rw [h2] at h1
      have h3 : 0 ≤ a * c - t := by
        by_contra hcon
        rw [not_le] at hcon
        have := mul_neg_of_pos_of_neg hapos hcon
        linarith
      linarith

private lemma diag_sum_le {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (s : Finset I) :
    ∑ i ∈ s, (X i i).re ≤ 1 := by
  rw [← h.tr]
  exact h.summ.sum_le_tsum s fun i _ => psd_diag_nonneg h i

/-! ### Rows of `X` as vectors of `ℓ²`, and the operator -/

private lemma row_sum_le {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I)
    (s : Finset I) : ∑ j ∈ s, ‖X i j‖ ^ 2 ≤ (X i i).re := by
  calc ∑ j ∈ s, ‖X i j‖ ^ 2 ≤ ∑ j ∈ s, (X i i).re * (X j j).re :=
        Finset.sum_le_sum fun j _ => psd_cs h i j
    _ = (X i i).re * ∑ j ∈ s, (X j j).re := by rw [Finset.mul_sum]
    _ ≤ (X i i).re * 1 := mul_le_mul_of_nonneg_left (diag_sum_le h s) (psd_diag_nonneg h i)
    _ = (X i i).re := mul_one _

/-- The conjugated `i`-th row of `X`. -/
private def rowVec {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I) : Hilbert I :=
  ⟨fun j => star (X i j), memℓp_gen' (C := (X i i).re) fun s => by simpa using row_sum_le h i s⟩

private lemma rowVec_apply {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i j : I) :
    rowVec h i j = star (X i j) := rfl

private lemma norm_rowVec_sq_le {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I) :
    ‖rowVec h i‖ ^ 2 ≤ (X i i).re := by
  have h1 := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (rowVec h i)
  have h2 : ‖rowVec h i‖ ^ (2 : ℝ≥0∞).toReal ≤ (X i i).re :=
    hasSum_le_of_sum_le h1 fun s => by
      simpa [rowVec_apply] using row_sum_le h i s
  simpa using h2

/-- `⟨rowᵢ, z⟩ = ∑ⱼ Xᵢⱼ zⱼ`. -/
private lemma hasSum_row {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i : I)
    (z : Hilbert I) : HasSum (fun j => X i j * z j) (inner ℂ (rowVec h i) z) := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (rowVec h i) z
  have e : (fun j => inner ℂ (rowVec h i j) (z j)) = fun j => X i j * z j := by
    funext j
    rw [RCLike.inner_apply, rowVec_apply, Complex.star_def, starRingEnd_self_apply, mul_comm]
  rwa [e] at h1

/-- `∑_{i ∈ s} |⟨rowᵢ, z⟩|² ≤ ‖z‖²` (Hilbert–Schmidt bound). -/
private lemma coord_bound {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (z : Hilbert I) (s : Finset I) : ∑ i ∈ s, ‖inner ℂ (rowVec h i) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h1 : ∀ i, ‖inner ℂ (rowVec h i) z‖ ^ 2 ≤ (X i i).re * ‖z‖ ^ 2 := by
    intro i
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (rowVec h i) z
    calc ‖inner ℂ (rowVec h i) z‖ ^ 2 ≤ (‖rowVec h i‖ * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ‖rowVec h i‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
      _ ≤ (X i i).re * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_rowVec_sq_le h i) (by positivity)
  calc ∑ i ∈ s, ‖inner ℂ (rowVec h i) z‖ ^ 2 ≤ ∑ i ∈ s, (X i i).re * ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (∑ i ∈ s, (X i i).re) * ‖z‖ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (diag_sum_le h s) (by positivity)
    _ = ‖z‖ ^ 2 := one_mul _

/-- The operator of `X` on `ℓ²`, coordinatewise `(A z)ᵢ = ∑ⱼ Xᵢⱼ zⱼ`. -/
private def opFun {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (z : Hilbert I) :
    Hilbert I :=
  ⟨fun i => inner ℂ (rowVec h i) z, memℓp_gen' (C := ‖z‖ ^ 2) fun s => by simpa using coord_bound h z s⟩

private lemma opFun_apply {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (z : Hilbert I) (i : I) : opFun h z i = inner ℂ (rowVec h i) z := rfl

private lemma norm_opFun_le {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (z : Hilbert I) : ‖opFun h z‖ ≤ ‖z‖ := by
  refine lp.norm_le_of_forall_sum_le (p := (2 : ℝ≥0∞)) (by norm_num) (norm_nonneg z) fun s => ?_
  simpa [opFun_apply] using coord_bound h z s

private def opLin {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) :
    Hilbert I →ₗ[ℂ] Hilbert I where
  toFun := opFun h
  map_add' x y := by
    ext i
    simp [opFun_apply]
  map_smul' a x := by
    ext i
    simp [opFun_apply]

private def opCLM {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) :
    Hilbert I →L[ℂ] Hilbert I :=
  (opLin h).mkContinuous 1 fun z => by
    rw [one_mul]
    exact norm_opFun_le h z

private lemma opCLM_apply {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (z : Hilbert I) (i : I) : opCLM h z i = inner ℂ (rowVec h i) z := rfl

private lemma opCLM_entry {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) (i j : I) :
    inner ℂ (lp.single 2 i (1 : ℂ) : Hilbert I) (opCLM h (lp.single 2 j (1 : ℂ))) = X i j := by
  rw [lp.inner_single_left, opCLM_apply, lp.inner_single_right, rowVec_apply]
  simp

/-! ### Positivity -/

/-- The vector with coordinates `g i` for `i ∈ s` and `0` elsewhere. -/
private def finVec {I : Type} [DecidableEq I] (s : Finset I) (g : I → ℂ) : Hilbert I :=
  ∑ i ∈ s, lp.single 2 i (g i)

private lemma finVec_apply {I : Type} [DecidableEq I] (s : Finset I) (g : I → ℂ) (j : I) :
    finVec s g j = if j ∈ s then g j else 0 := by
  unfold finVec
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  exact Finset.sum_pi_single j (fun i => g i) s

private lemma opCLM_finVec_apply {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (s : Finset I) (g : I → ℂ) (i : I) : opCLM h (finVec s g) i = ∑ j ∈ s, X i j * g j := by
  have h1 := hasSum_row h i (finVec s g)
  have h2 : HasSum (fun j => X i j * finVec s g j) (∑ j ∈ s, X i j * finVec s g j) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by simp [finVec_apply, hj]
  rw [opCLM_apply, h1.unique h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [finVec_apply, hj]

/-- On finitely supported vectors `⟨A v, v⟩` is the (conjugated) quadratic form of `X`. -/
private lemma inner_opCLM_finVec {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X)
    (s : Finset I) (g : I → ℂ) :
    inner ℂ (opCLM h (finVec s g)) (finVec s g) =
      star (∑ i ∈ s, ∑ j ∈ s, star (g i) * X i j * g j) := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (opCLM h (finVec s g)) (finVec s g)
  have h2 : HasSum (fun i => inner ℂ (opCLM h (finVec s g) i) (finVec s g i))
      (∑ i ∈ s, inner ℂ (opCLM h (finVec s g) i) (finVec s g i)) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by simp [finVec_apply, hi]
  rw [h1.unique h2, star_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [opCLM_finVec_apply, finVec_apply, if_pos hi, RCLike.inner_apply, star_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul', Complex.star_def, map_mul, starRingEnd_self_apply]
  ring

private lemma opCLM_isPositive {I : Type} [DecidableEq I] {X : Matrix I I ℂ} (h : PsdTr X) :
    (opCLM h).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  -- the set of real non-negative complex numbers is closed
  have hclosed : IsClosed {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  -- finite truncations converge to `x`
  have hx : Tendsto (fun s : Finset I => finVec s x) atTop (𝓝 x) := by
    simpa [HasSum, finVec] using lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x
  have hlim : Tendsto (fun s : Finset I => inner ℂ (opCLM h (finVec s x)) (finVec s x)) atTop
      (𝓝 (inner ℂ (opCLM h x) x)) :=
    (((opCLM h).continuous.tendsto x).comp hx).inner hx
  have hmem : inner ℂ (opCLM h x) x ∈ {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} := by
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun s => ?_)
    have h3 := h.psd s x
    rw [Set.mem_ofPred_eq, inner_opCLM_finVec]
    simp only [Complex.star_def, Complex.conj_im, Complex.conj_re, neg_eq_zero]
    exact ⟨h3.1, h3.2⟩
  exact ⟨Complex.ext rfl (by simpa using hmem.1.symm), hmem.2⟩

/-! ### Square root -/

/-- A positive operator on a complex Hilbert space has a self-adjoint square root. -/
private lemma exists_sqrt_op {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : A.IsPositive) :
    ∃ B : H →L[ℂ] H, (∀ x y, inner ℂ (B x) y = inner ℂ x (B y)) ∧ ∀ x, B (B x) = A x := by
  have h0 : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr hA
  have hsa : IsSelfAdjoint (CFC.sqrt A) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
  have hmul : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A h0
  refine ⟨CFC.sqrt A, fun x y => ?_, fun x => ?_⟩
  · have h := ContinuousLinearMap.adjoint_inner_left (CFC.sqrt A) y x
    rw [hsa.adjoint_eq] at h
    exact h
  · conv_rhs => rw [← hmul]
    rfl

/-! ### Nuclear expansions from countable families -/

/-- A countable rank-one family with summable weights gives a nuclear expansion. -/
private lemma symmetric_expansion_family {I ι : Type} [Countable ι] {X : Matrix I I ℂ}
    (L : ι → Hilbert I) (hw : Summable fun a => ‖L a‖ * ‖L a‖)
    (hX : ∀ i j, HasSum (fun a => L a i * star (L a j)) (X i j)) : ∃ e : NuclearExpansion X, e.left = e.right := by
  obtain ⟨g, hg⟩ := exists_injective_nat ι
  have key1 : (fun k => ‖Function.extend g L 0 k‖ * ‖Function.extend g L 0 k‖) =
      Function.extend g (fun a => ‖L a‖ * ‖L a‖) 0 := by
    funext k
    by_cases hk : ∃ a, g a = k
    · obtain ⟨a, rfl⟩ := hk
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hk]
  have key2 : ∀ i j, (fun k => (Function.extend g L 0 k) i * star ((Function.extend g L 0 k) j)) =
      Function.extend g (fun a => L a i * star (L a j)) 0 := by
    intro i j
    funext k
    by_cases hk : ∃ a, g a = k
    · obtain ⟨a, rfl⟩ := hk
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hk]
  exact ⟨{ left := Function.extend g L 0
           right := Function.extend g L 0
           summable := by
             rw [key1]
             exact (summable_extend_zero hg).mpr hw
           coefficients := by
             intro i j
             rw [key2 i j, tsum_extend_zero hg]
             exact (hX i j).tsum_eq.symm }, rfl⟩

/-- Trace class from positivity and a summable diagonal: `X i j = ∑ₘ (B eₘ) i * conj ((B eₘ) j)` with
`B = X^{1/2}`. -/
private lemma from_psd {I : Type} [Countable I] [DecidableEq I] {X : Matrix I I ℂ}
    (h : PsdTr X) : ∃ e : NuclearExpansion X, e.left = e.right := by
  obtain ⟨B, hBsa, hBB⟩ := exists_sqrt_op (opCLM h) (opCLM_isPositive h)
  have hentry : ∀ i j, inner ℂ (B (lp.single 2 i (1 : ℂ))) (B (lp.single 2 j (1 : ℂ))) = X i j := by
    intro i j
    rw [hBsa, hBB, opCLM_entry]
  have hcoord : ∀ m i, (B (lp.single 2 i (1 : ℂ))) m = star ((B (lp.single 2 m (1 : ℂ))) i) := by
    intro m i
    have h1 : inner ℂ (lp.single 2 m (1 : ℂ) : Hilbert I) (B (lp.single 2 i (1 : ℂ))) =
        (B (lp.single 2 i (1 : ℂ))) m := by
      rw [lp.inner_single_left]
      simp
    have h2 : inner ℂ (B (lp.single 2 m (1 : ℂ))) (lp.single 2 i (1 : ℂ) : Hilbert I) =
        star ((B (lp.single 2 m (1 : ℂ))) i) := by
      rw [lp.inner_single_right]
      simp
    rw [← h1, ← hBsa, h2]
  refine symmetric_expansion_family (ι := I) (fun m => B (lp.single 2 m (1 : ℂ))) ?_ ?_
  · refine h.summ.congr fun m => ?_
    have h1 := hentry m m
    rw [inner_self_eq_norm_sq_to_K] at h1
    rw [← h1]
    simp [sq]
  · intro i j
    have hs := lp.hasSum_inner (𝕜 := ℂ) (B (lp.single 2 i (1 : ℂ))) (B (lp.single 2 j (1 : ℂ)))
    rw [hentry] at hs
    refine hs.congr_fun fun m => ?_
    rw [RCLike.inner_apply, hcoord m i, hcoord m j, Complex.star_def,
      starRingEnd_self_apply, mul_comm]

/-- A density admits a positive nuclear expansion obtained from its positive square root. -/
theorem positive_expansion {I : Type} [Countable I] (X : Matrix I I ℂ) (h : IsDensity X) :
    ∃ e : NuclearExpansion X, e.left=e.right := by
  classical
  exact from_psd ⟨h.2.1,h.2.2.1,h.2.2.2⟩
end GaussianUncertainty
end
end

section
open GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory Filter
open scoped ComplexOrder Matrix
noncomputable section
namespace GaussianUncertainty
abbrev Dir (n : ℕ) := Fin n × Fin 2 → ℝ

private theorem gram_entry {n : ℕ} (x y : Dir n) (f : Hilbert (Occupation (Fin n))) :
    inner ℂ (Dop (zetaOf x) f) (Dop (zetaOf y) f) =
      ph (-(zetaOf x)) (zetaOf y) * inner ℂ f (Dop (zetaOf (y-x)) f) := by
  have hs : -(zetaOf x) + zetaOf y = zetaOf (y-x) := by
    funext j; simp [zetaOf]; ring
  change inner ℂ (Deq (zetaOf x) f) (Dop (zetaOf y) f) = _
  rw [LinearIsometryEquiv.inner_map_eq_flip,Deq_symm_apply,Dop_mul,inner_smul_right,hs]

theorem gram_nonnegative {n : ℕ} {J : Type} [Fintype J] (ρ : State (Occupation (Fin n)))
    (x : J → Dir n) (c : J → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i)*c j*(ph (-(zetaOf (x i))) (zetaOf (x j)) *
      oscillatorCharacteristic ρ.coefficients (x j - x i))).re := by
  obtain ⟨e,he⟩ := positive_expansion ρ.coefficients ρ.density
  let v := e.left
  have hv : Summable (fun k => ‖v k‖*‖v k‖) := by simpa only [v,he] using e.summable
  let A := nucOp v v
  have hA := nucOp_isNuc v v hv
  have hm : matOf A = ρ.coefficients := by
    funext i j
    rw [e.coefficients]; exact (isNuc_entry hA i j).tsum_eq.symm.trans (by rw [← he])
  let f (i : J) (k : ℕ) := Dop (zetaOf (x i)) (v k)
  have hg (i j : J) :
      HasSum (fun k => star (c i)*c j*inner ℂ (f i k) (f j k))
        (star (c i)*c j*(ph (-(zetaOf (x i))) (zetaOf (x j)) *
          oscillatorCharacteristic ρ.coefficients (x j-x i))) := by
    have hsum : Summable (fun k => inner ℂ (v k) (Dop (zetaOf (x j-x i)) (v k))) := by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hv
      intro k; simpa using norm_inner_le_norm (v k) (Dop (zetaOf (x j-x i)) (v k))
    rw [← hm,char_eq hA]
    exact ((hsum.hasSum.mul_left _).mul_left _).congr_fun (fun k => by rw [gram_entry])
  have hall := hasSum_sum (s := Finset.univ) (fun i _ => hasSum_sum (s := Finset.univ) (fun j _ => hg i j))
  have term (k : ℕ) : (∑ i, ∑ j, star (c i)*c j*inner ℂ (f i k) (f j k)) =
      inner ℂ (∑ i, c i • f i k) (∑ i, c i • f i k) := by
    rw [sum_inner]; apply Finset.sum_congr rfl; intro i _
    rw [inner_sum]; apply Finset.sum_congr rfl; intro j _
    rw [inner_smul_left, inner_smul_right, Complex.star_def]; ring
  have ht := Complex.hasSum_re hall
  rw [← ht.tsum_eq]
  exact tsum_nonneg (fun k => by rw [term,inner_self_eq_norm_sq_to_K]; change 0 ≤ (((‖∑ i, c i • f i k‖ : ℝ) : ℂ)^2).re; rw [← Complex.ofReal_pow,Complex.ofReal_re]; positivity)
end GaussianUncertainty
end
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
open Filter Topology
namespace GaussianUncertainty

/-- Positive definiteness of exp(t K) for all t>0 implies conditional positivity of K. -/
theorem conditional_exp {J : Type} [Fintype J] (K : J → J → ℂ) (c : J → ℂ) (hc : ∑ j,c j = 0)
    (h : ∀ t : ℝ, 0<t → 0 ≤ (∑ i, ∑ j, star (c i)*c j*Complex.exp ((t:ℂ)*K i j)).re) :
    0 ≤ (∑ i, ∑ j, star (c i)*c j*K i j).re := by
  let F (z : ℂ) := ∑ i, ∑ j, star (c i)*c j*Complex.exp (z*K i j)
  let D := ∑ i, ∑ j, star (c i)*c j*K i j
  have H : HasDerivAt F D (0:ℂ) := by
    apply HasDerivAt.fun_sum; intro i _
    apply HasDerivAt.fun_sum; intro j _
    simpa using (((Complex.hasDerivAt_exp _).comp 0 ((hasDerivAt_id (0:ℂ)).mul_const (K i j))).const_mul (star (c i)*c j))
  have Hz : F 0 = 0 := by
    simp [F,← Finset.mul_sum,hc]
  have HR : HasDerivAt (fun t : ℝ => (F t).re) D.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 H.comp_ofReal
  have lim := HR.tendsto_slope_zero.mono_left (nhdsWithin_mono (0:ℝ) (show Set.Ioi 0 ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [zero_add, Complex.ofReal_zero, Hz, Complex.zero_re, sub_zero,smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt (show 0<x from hx))) (h x hx)
end GaussianUncertainty
end

section
open Matrix
open scoped Matrix
namespace GaussianUncertainty
/-- Testing the directional uncertainty inequality at exactly half of S⁻¹Ωz gives the matrix inequality. -/
theorem inverse_bound {d : Type} [Fintype d] [DecidableEq d] (S O : Matrix d d ℝ) (hS : S.PosDef)
    (h : ∀ x y : d → ℝ, x ⬝ᵥ O *ᵥ y ≤ (x ⬝ᵥ S *ᵥ x) + y ⬝ᵥ S *ᵥ y) :
    (S - (1/4:ℝ) • (Oᵀ*S⁻¹*O)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  have hQ : (Oᵀ*S⁻¹*O).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.posSemidef.conjTranspose_mul_mul_same O
  refine ⟨hS.isHermitian.sub (hQ.smul (show (0:ℝ)≤1/4 by norm_num)).isHermitian,?_⟩
  intro z
  let a := O *ᵥ z
  let b := S⁻¹ *ᵥ a
  have hb : S *ᵥ b = a := by
    dsimp [b]; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),Matrix.one_mulVec]
  have H := h ((1/2:ℝ) • b) z
  change ((1/2:ℝ) • b) ⬝ᵥ a ≤ _ at H
  rw [Matrix.mulVec_smul,hb,smul_dotProduct,smul_dotProduct,dotProduct_smul] at H
  have he : z ⬝ᵥ (Oᵀ*S⁻¹*O) *ᵥ z = b ⬝ᵥ a := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul, he, smul_eq_mul,
    sub_nonneg] using (show (1/4:ℝ)*(b ⬝ᵥ a) ≤ z ⬝ᵥ S *ᵥ z by simp only [smul_eq_mul] at H; linarith)
end GaussianUncertainty
end

section
open Matrix GaussianLearningKL.Fock BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open scoped Matrix
noncomputable section
namespace GaussianUncertainty
def Omega (n : ℕ) : Matrix (G n) (G n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0

lemma omega_eq {n : ℕ} (u v : G n → ℝ) : omega u v = u ⬝ᵥ Omega n *ᵥ v := by
  simp [Omega, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, omega,Finset.sum_sub_distrib, Matrix.neg_mulVec, Finset.sum_neg_distrib]
  ring

private theorem scaled_entry {n : ℕ} (ρ : State (Occupation (Fin n))) (S : Matrix (G n) (G n) ℝ)
    (hg : IsGaussianState ρ 0 S) (t : ℝ) (ht : 0≤t) (u v : G n → ℝ) :
    ph (-(zetaOf (lift (Real.sqrt t • u)))) (zetaOf (lift (Real.sqrt t • v))) *
       oscillatorCharacteristic ρ.coefficients (lift (Real.sqrt t • v) - lift (Real.sqrt t • u)) =
      Complex.exp ((t:ℂ)*kern S u v) := by
  have hd : lift (Real.sqrt t • v) - lift (Real.sqrt t • u) = lift (Real.sqrt t • (v-u)) := by
    funext i; simp [lift, mul_sub]
  have hq : quad S (Real.sqrt t • (v-u)) = t*quad S (v-u) := by
    simp only [quad, Matrix.mulVec_smul, smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt ht]
  have hw : omega (Real.sqrt t • u) (Real.sqrt t • v) = t*omega u v := by
    unfold omega; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    calc _ = (Real.sqrt t)^2*(u (.inl i)*v (.inr i)-u (.inr i)*v (.inl i)) := by ring
         _ = _ := by rw [Real.sq_sqrt ht]
  rw [hd,phase_gauss,char_gauss ρ S hg, hq,hw,← Complex.exp_add]
  congr 1; unfold kern; push_cast; ring

private theorem test {n : ℕ} (ρ : State (Occupation (Fin n))) (S : Matrix (G n) (G n) ℝ)
    (hg : IsGaussianState ρ 0 S) (u v : G n → ℝ) :
    omega u v ≤ quad S u + quad S v := by
  let x : Fin 3 → G n → ℝ := ![0,u,v]
  let c : Fin 3 → ℂ := ![-1-Complex.I,1,Complex.I]
  have hc : ∑ j,c j = 0 := by simp [c, Fin.sum_univ_succ]
  have H := conditional_exp (fun i j => kern S (x i) (x j)) c hc (by
    intro t ht
    have hh := gram_nonnegative ρ (fun i => lift (Real.sqrt t • x i)) c
    simp_rw [scaled_entry ρ S hg t ht.le] at hh; exact hh)
  have w1 (z : G n → ℝ) : omega 0 z = 0 := by simp [omega]
  have w2 (z : G n → ℝ) : omega z 0 = 0 := by simp [omega]
  have w3 : omega v u = -omega u v := by
    unfold omega; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _;ring
  have qn (z : G n → ℝ) : quad S (-z) = quad S z := by simp [quad, Matrix.mulVec_neg, dotProduct_neg]
  have q0 : quad S 0 = 0 := by simp [quad]
  simp [x,c,Fin.sum_univ_succ,kern,w1,w2,w3,q0,qn,Complex.mul_re,Complex.mul_im] at H
  linarith

/-- The Robertson–Schrödinger uncertainty relation in the vacuum-I/2 convention,
expressed by the Schur complement of the real covariance. -/
theorem physical_covariance {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : G n → ℝ)
    (S : Matrix (G n) (G n) ℝ) (hg : IsGaussianState ρ μ S) :
    (S - (1/4:ℝ) • ((Omega n)ᵀ * S⁻¹ * Omega n)).PosSemidef := by
  obtain ⟨σ,hσ⟩ := gaussianState_exists_of_le ρ μ S hg 0 S (by rw [sub_self]; exact Matrix.PosSemidef.zero)
  apply inverse_bound S (Omega n) (gaussian_overlap ρ ρ μ μ S S hg hg).1
  intro u v
  exact omega_eq u v ▸ test σ S hσ u v
end GaussianUncertainty
end
end

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn
open scoped Matrix

theorem proof_of_uncertainty {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hg : IsGaussianState ρ μ S) :
    let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
    (S - (1/4:ℝ) • (Ωᵀ * S⁻¹ * Ω)).PosSemidef := GaussianUncertainty.physical_covariance ρ μ S hg

end VerifiedOneModeUncertainty

namespace VerifiedOneModeTransfer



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
open GaussianLearningKL GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open LogLogJam LogLogJam.Supplement BosonicResources BosonicLearn
open scoped Matrix ENNReal
namespace OneModeTomography
noncomputable section
abbrev J := Fin 1 ⊕ Fin 1
def slot : J ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := fun i => if i=0 then Sum.inl 0 else Sum.inr 0
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def packed (A : Matrix (Fin 2) (Fin 2) ℝ) := A.submatrix slot slot

private theorem tanh_half_log (L : ℝ) (hL : 0 < L) :
    Real.tanh (Real.log L/2) = (L-1)/(L+1) := by
  let r := Real.log L/2
  have e2 : Real.exp r * Real.exp r = L := by
    rw [← Real.exp_add, show r+r=Real.log L by dsimp [r]; ring, Real.exp_log hL]
  change Real.tanh r = _
  rw [Real.tanh_eq, Real.exp_neg]
  have hx := Real.exp_pos r
  have hden : 0 < Real.exp r + (Real.exp r)⁻¹ := by positivity
  field_simp
  nlinarith [e2]

private theorem squeezed_state (L θ : ℝ) (hL : 1 ≤ L) :
    ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ 0 (packed ((1/2 : ℝ) • Vsq L θ)) := by
  let r := Real.log L/2
  have hr : 0 ≤ r := div_nonneg (Real.log_nonneg hL) (by norm_num)
  obtain ⟨ρ,hρ,_⟩ := squeezed_fock_realization r θ hr
  refine ⟨ρ,?_⟩
  have h := hρ.2
  unfold IsGaussQP at h
  have hm : (Matrix.of fun _ _ : Fin 1 => (Real.tanh r : ℂ) * Complex.exp ((2*θ : ℝ)*Complex.I)) =
      ((((L-1)/(L+1) : ℝ) * Complex.exp (2*θ*Complex.I)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [r,tanh_half_log L (by linarith : 0<L)]
  have hcov : (1/2:ℝ) • qpMat (VsqK L θ 1) = packed ((1/2:ℝ) • Vsq L θ) := by
    ext i j
    cases i with
    | inl i => cases j with
               | inl j => fin_cases i; fin_cases j; simp [packed,slot,qpMat,qpIdx,VsqK,Matrix.kroneckerMap_apply]
               | inr j => fin_cases i; fin_cases j; simp [packed,slot,qpMat,qpIdx,VsqK,Matrix.kroneckerMap_apply]
    | inr i => cases j with
               | inl j => fin_cases i; fin_cases j; simp [packed,slot,qpMat,qpIdx,VsqK,Matrix.kroneckerMap_apply]
               | inr j => fin_cases i; fin_cases j; simp [packed,slot,qpMat,qpIdx,VsqK,Matrix.kroneckerMap_apply]
  rw [hm,(lemma_4_8 L θ hL 1).2,hcov] at h
  simpa only [show (qpVec (0 : Q 1 → ℝ)) = 0 by funext i; cases i <;> rfl] using h

private theorem rotate_pure (a b c : ℝ) (ha : 0<a) (hc : 0<c) (hd : a*c-b^2=1/4) :
    ∃ L θ : ℝ, 1 ≤ L ∧ (1/2 : ℝ) • Vsq L θ = !![a,b;b,c] := by
  let z : ℂ := ⟨a-c,2*b⟩
  let R := ‖z‖
  let θ := z.arg/2
  let L := a+c+R
  have hnorm : R^2=(a-c)^2+(2*b)^2 := by
    rw [show R^2=Complex.normSq z from Complex.sq_norm _]
    dsimp [z,Complex.normSq]
    ring
  have h1 : 1 ≤ a+c := by nlinarith [sq_nonneg (a-c),sq_nonneg b]
  have hL : 1 ≤ L := by dsimp [L,R]; linarith [norm_nonneg z]
  have hInv : L⁻¹=a+c-R := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [L]
    nlinarith
  have h2 : 2*θ=z.arg := by dsimp [θ]; ring
  have hCS := Real.sin_sq_add_cos_sq θ
  have hcos := Complex.norm_mul_cos_arg z
  have hsin := Complex.norm_mul_sin_arg z
  change R*Real.cos z.arg = a-c at hcos
  change R*Real.sin z.arg = 2*b at hsin
  rw [← h2, Real.cos_two_mul] at hcos
  rw [← h2, Real.sin_two_mul] at hsin
  refine ⟨L,θ,hL,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Vsq,rot,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,smul_eq_mul,hInv,L] <;> norm_num <;>
    nlinarith [congrArg (R*·) hCS,congrArg ((a+c)*·) hCS]

theorem state_two {a b c : ℝ} (ha : 0<a) (hc : 0<c) (hdet : a*c-b^2=1/4) :
    ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ 0 (packed !![a,b;b,c]) := by
  obtain ⟨L,θ,hL,he⟩ := rotate_pure a b c ha hc hdet
  obtain ⟨ρ,hρ⟩ := squeezed_state L θ hL
  exact ⟨ρ,he ▸ hρ⟩
end
end OneModeTomography
end

section
open OneModeTomography GaussianUncertainty BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open scoped Matrix MatrixOrder
noncomputable section
namespace FockLift

theorem symp_two {A : Matrix J J ℝ} (hd : A.det=1) (u v : J → ℝ) :
    omega (A *ᵥ u) (A *ᵥ v) = omega u v := by
  have he := Matrix.det_submatrix_equiv_self slot.symm A
  rw [hd,Matrix.det_fin_two] at he
  change A (.inl 0) (.inl 0)*A (.inr 0) (.inr 0)-A (.inl 0) (.inr 0)*A (.inr 0) (.inl 0)=1 at he
  simp [omega,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  linear_combination (u (.inl 0)*v (.inr 0)-u (.inr 0)*v (.inl 0))*he

theorem one_whiten (S : Matrix J J ℝ) (hs : S.PosDef) :
    ∃ A : Matrix J J ℝ, A.det=1 ∧ Aᵀ*S*A=Real.sqrt S.det • 1 := by
  let R := CFC.sqrt S
  have hR : R.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt S hs.isStrictlyPositive)
  have hr : R * R = S := CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg
  have hd : R.det = Real.sqrt S.det := by simpa [R,RCLike.sqrt_of_nonneg hs.det_pos.le] using hs.posSemidef.det_sqrt
  let α := Real.sqrt S.det
  have ha : 0<α := Real.sqrt_pos.mpr hs.det_pos
  let A := Real.sqrt α • R⁻¹
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hsym : (R⁻¹)ᵀ=R⁻¹ := hR.inv.isHermitian.eq
  refine ⟨A,?_,?_⟩
  · unfold A; rw [Matrix.det_smul, Matrix.det_nonsing_inv,hd]
    rw [show Fintype.card J=2 by decide, Ring.inverse_eq_inv]; change (Real.sqrt α)^2 * α⁻¹ = 1
    rw [Real.sq_sqrt ha.le,mul_inv_cancel₀ ha.ne']
  · unfold A; rw [Matrix.transpose_smul,hsym,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      Real.mul_self_sqrt ha.le,← hr,← Matrix.mul_assoc (R⁻¹),Matrix.nonsing_inv_mul _ hunit,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hunit]; rw [hr]

theorem pure_one {T : Matrix J J ℝ} (hT : T.PosDef) (hd : T.det=1/4) :
    ∃ (σ : State (Occupation (Fin 1))) (ψ : Hilbert (Occupation (Fin 1))),
      ‖ψ‖=1 ∧ σ.coefficients=rankOne ψ ∧ IsGaussianState σ 0 T := by
  let B := T.submatrix slot.symm slot.symm
  have hB : B.PosDef := hT.submatrix slot.symm.injective
  have he : B=!![B 0 0,B 0 1;B 0 1,B 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact congrFun (congrFun hB.isHermitian.eq 0) 1
  have hdet : B 0 0 * B 1 1 - (B 0 1)^2=1/4 := by
    have H : B.det = 1/4 := (Matrix.det_submatrix_equiv_self slot.symm T).trans hd
    conv at H => lhs; rw [he]
    simpa [Matrix.det_fin_two,pow_two] using H
  obtain ⟨ρ,hP⟩ := state_two hB.diag_pos hB.diag_pos hdet
  rw [← he] at hP
  have he' : packed B=T := by ext i j; simp [packed,B]
  rw [he'] at hP
  have hz : IsGaussianState ρ 0 T := hP
  obtain ⟨ψ,hψ,hp⟩ := (pure_iff_det ρ 0 T hz).2 (by simpa using hd)
  exact ⟨ρ,ψ,hψ,hp,hz⟩
end FockLift
end
end

section
open BosonicResources BosonicLearn
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open scoped Matrix
namespace OneModeTomography
noncomputable section

theorem one_det {ρ : State (Occupation (Fin 1))} {m : J → ℝ} {S : Matrix J J ℝ}
    (hg : IsGaussianState ρ m S) : (1:ℝ)/4 ≤ S.det := by
  let u : J := Sum.inl 0
  let v : J := Sum.inr 0
  let O : Matrix J J ℝ := Matrix.fromBlocks 0 (1:Matrix (Fin 1) (Fin 1) ℝ) (-1) 0
  have hU := VerifiedOneModeUncertainty.proof_of_uncertainty ρ m S hg
  have h := hU.diag_nonneg (i:=u)
  change 0 ≤ S u u - (1:ℝ)/4*(Oᵀ*S⁻¹*O) u u at h
  have he : (Oᵀ*S⁻¹*O) u u = S⁻¹ v v := by
    simp [O,u,v,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.transpose_apply]
  let B := S.submatrix slot.symm slot.symm
  have hdet : B.det = S.det := Matrix.det_submatrix_equiv_self _ _
  have hbi : B⁻¹ 1 1 = S⁻¹ v v := by
    rw [show B⁻¹ = (S⁻¹).submatrix slot.symm slot.symm from Matrix.inv_submatrix_equiv _ _ _]
    rfl
  have hpos := (gaussian_overlap _ _ _ _ _ _ hg hg).1
  have hdiag := hpos.diag_pos (i:=u)
  have hd := hpos.det_pos
  have hinv : S⁻¹ v v = S u u / S.det := by
    rw [← hbi,Matrix.inv_def,Matrix.smul_apply,Matrix.adjugate_fin_two,hdet]
    simp [u,B,slot,div_eq_inv_mul]
  rw [he,hinv] at h
  have hw : 1/4 * S u u ≤ S u u * S.det := by
    apply (div_le_iff₀ hd).mp
    linarith [show 1/4 * (S u u / S.det) = (1/4 * S u u)/S.det by ring]
  exact le_of_mul_le_mul_left (a:=S u u) (by linarith) hdiag

end
end OneModeTomography
end

section
open GaussianUncertainty GaussianLearningKL.Fock GaussianLearningKL
open OneModeTomography BosonicResources BosonicLearn Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open scoped Matrix MatrixOrder
noncomputable section
namespace FockLift
theorem whitening_unitary (ρ : State (Occupation (Fin 1))) (μ : J → ℝ) (S : Matrix J J ℝ)
    (hg : IsGaussianState ρ μ S) :
    ∃ (A : Matrix J J ℝ) (α : ℝ) (U : H 1 ≃ₗᵢ[ℂ] H 1), IsUnit A ∧ 1/2 ≤ α ∧ Aᵀ*S*A=α • 1 ∧
      ∀ u f, U (W u f) = W (A *ᵥ u) (U f) := by
  let α := Real.sqrt S.det
  have hs := (gaussian_overlap ρ ρ μ μ S S hg hg).1
  have ha : 0<α := Real.sqrt_pos.mpr hs.det_pos
  have hα : 1/2≤α := by
    have H := one_det hg
    nlinarith [Real.sq_sqrt hs.det_pos.le]
  let V : Matrix J J ℝ := (1/(2*α):ℝ) • S
  have hv : V.PosDef := hs.smul (by positivity)
  have hd : V.det=1/4 := by
    dsimp [V]; rw [Matrix.det_smul,show Fintype.card J=2 by decide]
    have hα2 : α^2 = S.det := Real.sq_sqrt hs.det_pos.le
    rw [← hα2]; field_simp; norm_num
  obtain ⟨σ,φ,hφ,hf,hσ⟩ := pure_one hv hd
  let I₀ := (1/2:ℝ) • (1 : Matrix J J ℝ)
  obtain ⟨τ,ψ,hψ,hp,hτ⟩ := pure_one (T:=I₀) ((Matrix.PosDef.one).smul (by norm_num))
    (by simp [I₀,Matrix.det_smul,show Fintype.card J=2 by decide]; norm_num)
  obtain ⟨A,hA,hw⟩ := one_whiten S hs
  have hU : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [hA]; exact isUnit_one)
  have hc : Aᵀ*V*A=I₀ := by
    unfold V; rw [Matrix.mul_smul,Matrix.smul_mul,hw]
    change _ • (α • _) = _; rw [smul_smul]; congr 1; field_simp
  obtain ⟨U,hu⟩ := implement ψ φ τ σ (by intro h; simp [h] at hψ) (by intro h; simp [h] at hφ)
    hp hf I₀ V A hτ hσ hc (symp_two hA) (Matrix.mulVec_surjective_iff_isUnit.mpr hU)
  exact ⟨A,α,U,hU,hα,hw,hu⟩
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

theorem classical_one_bounds (ρ σ : State (Occupation (Fin 1))) (μ ν : G 1 → ℝ) (T : Matrix (G 1) (G 1) ℝ)
    (a z : ℝ) (ha : 1/2 ≤ a) (hz : 0<z)
    (hr : IsGaussianState ρ μ (a • 1)) (hs : IsGaussianState σ ν T)
    (hl : (T-a • 1).PosSemidef) (hu : ((1+250*z) • (a • 1)-T).PosSemidef)
    (hm : (ν-μ) ⬝ᵥ ((a • (1 : Matrix (G 1) (G 1) ℝ))⁻¹ *ᵥ (ν-μ)) ≤ 200*z^2) :
    traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal (5000*z) := by
  let S : Matrix (G 1) (G 1) ℝ := a • 1
  have ha' : 0<a := by linarith
  have hclass : (S-(1/2:ℝ) • 1).PosSemidef := by
    change (a • (1 : Matrix (G 1) (G 1) ℝ) - _).PosSemidef
    rw [← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr ha)
  obtain ⟨τ,hτ⟩ := gaussianState_exists_of_le ρ μ S hr ν S (by rw [sub_self]; exact Matrix.PosSemidef.zero)
  have H1 := cov_perturbation_classical τ σ ν S T hclass hl hτ hs
  have H2 := lemma_18_classical ρ τ μ ν S hclass hr hτ
  have hinv : S⁻¹ = a⁻¹ • (1 : Matrix (G 1) (G 1) ℝ) := by
    let _ := invertibleOfNonzero ha'.ne'
    rw [show S = a • 1 from rfl,Matrix.inv_smul _ _ (by simp),inv_one,invOf_eq_inv]
  have ht := hu.trace_nonneg
  have hc : Fintype.card (G 1) = 2 := by decide
  simp only [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,hc,smul_eq_mul] at ht
  have htrace : 2*(S⁻¹*(T-S)).trace ≤ 1000*z := by
    rw [hinv, Matrix.smul_mul, Matrix.one_mul,Matrix.trace_smul,Matrix.trace_sub]
    simp only [S,Matrix.trace_smul,Matrix.trace_one,hc,smul_eq_mul]
    push_cast
    rw [show 2 * (a⁻¹ * (T.trace-a*(2:ℝ))) = (2*(T.trace-a*2))/a by ring,div_le_iff₀ ha']
    push_cast at ht; nlinarith
  have hmean : Real.sqrt ((ν-μ) ⬝ᵥ S⁻¹ *ᵥ (ν-μ)) / Real.sqrt 2 ≤ 20*z := by
    have h0 := (Real.sqrt_le_sqrt hm)
    have h1 : Real.sqrt (200*z^2) ≤ 20*z := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [sq_nonneg z]⟩
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).mpr
    exact (h0.trans h1).trans (le_mul_of_one_le_right (by positivity) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]))
  calc _ ≤ traceDist σ.coefficients τ.coefficients + traceDist τ.coefficients ρ.coefficients := traceDist_triangle _ _ _
       _ ≤ ENNReal.ofReal (1000*z) + ENNReal.ofReal (20*z) := add_le_add (H1.trans (ENNReal.ofReal_le_ofReal htrace)) (H2.trans (ENNReal.ofReal_le_ofReal hmean))
       _ ≤ _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith)
end FockLift
end
end

section
open GaussianUncertainty OneModeTomography FockLift
open BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix MatrixOrder ENNReal
theorem proof_of_transfer (ρ σ : State (Occupation (Fin 1))) (μ ν : Fin 1 ⊕ Fin 1 → ℝ)
    (S T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (hρ : IsGaussianState ρ μ S) (hσ : IsGaussianState σ ν T)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/1000)
    (hl : (T-S).PosSemidef) (hu : ((1+250*z) • S-T).PosSemidef)
    (hm : (ν-μ) ⬝ᵥ (S⁻¹ *ᵥ (ν-μ)) ≤ 200*z^2) :
    traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal (5000*z) := by
  obtain ⟨A,a,U,hA,ha,hw,hU⟩ := whitening_unitary ρ μ S hρ
  obtain ⟨ρ',σ',hr,hs,htrace⟩ := transport_pair U A hU ρ σ μ ν S T hρ hσ
  rw [hw] at hr
  rw [← htrace]
  apply classical_one_bounds ρ' σ' (Aᵀ*ᵥμ) (Aᵀ*ᵥν) (Aᵀ*T*A) a z ha hz hr hs
  · rw [← hw,← Matrix.sub_mul,← Matrix.mul_sub]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hl.conjTranspose_mul_mul_same A
  · rw [← hw]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using hu.conjTranspose_mul_mul_same A
  · rw [← hw,← Matrix.mulVec_sub,inverse_quad_congr S A hA]
    exact hm
end

end VerifiedOneModeTransfer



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

def quadrature {n : ℕ} (x : Fin n × Fin 2) : Fin n ⊕ Fin n :=
  if x.2=0 then Sum.inl x.1 else Sum.inr x.1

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


end
end GaussianLearningKL

end

section

open GaussianLearningKL GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne IsTraceClass)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory BosonicResources BosonicLearn
open scoped Matrix ENNReal
namespace GaussianSeedPOVM
noncomputable section

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

private def swapIdx (n : ℕ) : (Fin n × Fin 2) ≃ (Fin n ⊕ Fin n) where
  toFun a := if a.2=0 then Sum.inr a.1 else Sum.inl a.1
  invFun := Sum.elim (fun i => (i,1)) (fun i => (i,0))
  left_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl
  right_inv := by rintro (i|i) <;> rfl

private def signE {n : ℕ} (a : Fin n × Fin 2) : ℝ ≃ᵐ ℝ :=
  if a.2=0 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ

def phaseSpace (n : ℕ) : Coord n ≃ᵐ (Fin n × Fin 2 → ℝ) :=
  ((MeasurableEquiv.toLp 2 ((Fin n ⊕ Fin n) → ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (swapIdx n).symm)).trans
      (MeasurableEquiv.piCongrRight signE)

theorem phaseSpace_mp (n : ℕ) : MeasurePreserving (phaseSpace n) volume volume := by
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (swapIdx n).symm)).trans ?_
  refine volume_preserving_pi (fun a : Fin n × Fin 2 => ?_)
  change MeasurePreserving (signE a) volume volume
  by_cases h : a.2=0
  · rw [signE,if_pos h]
    exact MeasurePreserving.id (volume : Measure ℝ)
  · simpa [signE,h] using (volume : Measure ℝ).measurePreserving_neg

def meanIdx {n : ℕ} (x : Coord n) (a : Fin n × Fin 2) := x (quadrature a)

theorem zeta_phaseSpace {n : ℕ} (x : Coord n) :
    zetaOf (phaseSpace n x) = zOf (meanIdx x) := by
  funext i
  have hq : phaseSpace n x (i,0)=x (Sum.inr i) := rfl
  have hp : phaseSpace n x (i,1)= -x (Sum.inl i) := rfl
  simp [zetaOf,zOf,meanIdx,quadrature,hq,hp]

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

private theorem cross_basis {I : Type} [DecidableEq I] (ψ : Hilbert I) (u i j : I) :
    matOf (crossOp ψ (bv u)) i j = if j=u then ψ i else 0 := by
  by_cases h : j=u
  · subst j
    simp [matOf,crossOp,norm_bv]
  · simp [matOf,crossOp,inner_bv_right,bv_apply_ne h,h]

def orbit {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (x : Coord n) := Dop (zOf (meanIdx x)) ψ

/-- Continuous frame orthogonality for the Weyl translates of any normalized vector. -/
theorem frame {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (hψ : ‖ψ‖=1)
    (u v : Occupation (Fin n)) :
    Integrable (fun x => rankOne (orbit ψ x) u v) ∧
    (∫ x, rankOne (orbit ψ x) u v) = ((2*Real.pi)^n : ℝ) * (1 : Matrix _ _ ℂ) u v := by
  let A := fun u : Occupation (Fin n) => matOf (crossOp ψ (bv u))
  have hnuc (u) : IsTraceClass (A u) := ⟨expOf (cross_nuc ψ (bv u))⟩
  obtain ⟨_,_,_,_,hi,he⟩ := weyl_parseval (A u) (A v) (hnuc _) (hnuc _)
  have hchi (k ξ) : oscillatorCharacteristic (A k) ξ = (Dop (zetaOf ξ) ψ) k := by
    exact (cross_char ψ (bv k) ξ).trans (inner_bv_left _ _)
  simp_rw [hchi] at hi he
  let g (ξ : Fin n × Fin 2 → ℝ) := (Dop (zetaOf ξ) ψ) u * star ((Dop (zetaOf ξ) ψ) v)
  have hmap : (fun x => rankOne (orbit ψ x) u v) = g ∘ (phaseSpace n) := by
    funext x
    simp [g,rankOne,orbit,zeta_phaseSpace]
  rw [hmap]
  refine ⟨((phaseSpace_mp n).integrable_comp_emb (phaseSpace n).measurableEmbedding).mpr hi, ?_⟩
  change (∫ x, g (phaseSpace n x)) = _
  rw [(phaseSpace_mp n).integral_comp (phaseSpace n).measurableEmbedding, show ∫ ξ, g ξ = _ from he]
  congr 1
  simp_rw [A,cross_basis]
  by_cases hu : u=v
  · subst v
    simp [ite_mul,Complex.mul_conj']
    have hs := lp.hasSum_inner (𝕜 := ℂ) ψ ψ
    simpa [inner_self_eq_norm_sq_to_K,hψ] using hs.tsum_eq
  · simp [apply_ite₂, mul_ite,ite_mul,hu,Ne.symm hu,Matrix.one_apply]

end
end GaussianSeedPOVM

end

section

open GaussianLearningKL GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory BosonicResources BosonicLearn
open scoped Matrix ENNReal
namespace GaussianSeedPOVM
noncomputable section

private def form {I : Type} (s : Finset I) (z : I → ℂ) (X : Matrix I I ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j

private theorem form_one {I : Type} [DecidableEq I] (s : Finset I) (z : I → ℂ) :
    form s z 1 = ((∑ i ∈ s, ‖z i‖^2 : ℝ) : ℂ) := by
  simp [form,Matrix.one_apply,mul_ite,ite_mul,Complex.conj_mul']

private theorem form_add {I : Type} (s : Finset I) (z : I → ℂ) (A B : Matrix I I ℂ) :
    form s z (A+B) = form s z A + form s z B := by
  simp [form,mul_add,add_mul,Finset.sum_add_distrib]

/-- A continuous family of density operators whose coefficientwise integral is a
multiple of the identity defines a genuine Fock POVM. -/
theorem povm_of_resolution {I X : Type} [DecidableEq I] [MeasureSpace X]
    (R : X → State I) (b : ℝ) (hb : 0<b)
    (hint : ∀ i j, Integrable (fun x => (R x).coefficients i j))
    (hframe : ∀ i j, ∫ x, (R x).coefficients i j = (b : ℂ) * (1 : Matrix I I ℂ) i j) :
    ∃ P : FockPOVM I X, ∀ B i j, P.effect B i j = ((1/b : ℝ):ℂ) * ∫ x in B, (R x).coefficients i j := by
  let c : ℂ := ((1/b : ℝ):ℂ)
  let E (B : Set X) : Matrix I I ℂ := fun i j => c * ∫ x in B, (R x).coefficients i j
  have hI : E Set.univ = 1 := by
    funext i j
    simp [E,c,hframe,← mul_assoc, hb.ne']
  have hcomp (B : Set X) (hB : MeasurableSet B) : E B + E Bᶜ = 1 := by
    rw [← hI]
    funext i j
    change c * (∫ x in B, (R x).coefficients i j) + c * (∫ x in Bᶜ, (R x).coefficients i j) = _
    rw [← mul_add,integral_add_compl hB (hint _ _)]
    simp [E]
  have hpos (B : Set X) (s : Finset I) (z : I → ℂ) :
      (form s z (E B)).im=0 ∧ 0≤(form s z (E B)).re := by
    let g (x : X) := form s z (R x).coefficients
    have hgi : Integrable g (volume.restrict B) := integrable_finsetSum s (fun i _ =>
      integrable_finsetSum s fun j _ => ((hint i j).integrableOn.const_mul _).mul_const _)
    have hE : form s z (E B) = c * ∫ x in B, g x := by
      dsimp [E,g,form]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        ((hint i j).integrableOn.const_mul _).mul_const _),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => ((hint i j).integrableOn.const_mul _).mul_const _),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_mul_const,integral_const_mul]
      ring
    rw [hE]
    have hre := Complex.reCLM.integral_comp_comm hgi
    have him := Complex.imCLM.integral_comp_comm hgi
    simp only [Complex.reCLM_apply,Complex.imCLM_apply] at hre him
    have hgi0 : (∫ x in B, g x).im = 0 := by
      rw [← him]
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ((R x).density.2.1 s z).1)
    have hgi1 : 0 ≤ (∫ x in B, g x).re := by
      rw [← hre]
      exact integral_nonneg fun x => ((R x).density.2.1 s z).2
    simp [c,hgi0,Complex.mul_re,Complex.mul_im]
    positivity
  obtain ⟨P,hP⟩ := fockPOVM_of_effect E (fun B hB s z => by
      have hz := hpos B s z
      refine ⟨hz.1,hz.2,?_⟩
      have h := congrArg Complex.re (form_add s z (E B) (E Bᶜ))
      rw [hcomp B hB,form_one,Complex.ofReal_re,Complex.add_re] at h
      exact h ▸ le_add_of_nonneg_right (hpos Bᶜ s z).2)
    hI (fun i j f hf hd => (hasSum_integral_iUnion hf hd (hint i j).integrableOn).mul_left c)
  exact ⟨P,fun B i j => congrFun (congrFun (congrFun hP B) i) j⟩

/-- All phase-space translates of a centered pure Gaussian form a Gaussian POVM with
the same seed covariance. -/
theorem exists_of_pure {n : ℕ} (ρ : State (Occupation (Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hρ : IsGaussianState ρ 0 V) (hp : IsPure ρ) :
    ∃ P : FockPOVM (Occupation (Fin n)) (Coord n), IsGaussianMeasurement P V := by
  obtain ⟨ψ,h1,hψ⟩ := hp
  have hm : matOf (ketOp ψ) = ρ.coefficients := (ket_matrix ψ).trans hψ.symm
  have hD : IsDensity (matOf (ketOp ψ)) := hm ▸ ρ.density
  let R (x : Coord n) : State (Occupation (Fin n)) :=
    ⟨matOf (cj (ketOp ψ) (meanIdx x)), cj_density (ket_nuc ψ) hD _⟩
  have hcoef (x) : (R x).coefficients = rankOne (orbit ψ x) := by
    funext u v
    change (Deq _ (((inner ℂ ψ ((Deq _).symm (bv v))) : ℂ) • ψ)) u = _
    rw [map_smul, ← LinearIsometryEquiv.inner_map_eq_flip, inner_bv_right]
    simp [orbit,rankOne,Deq_apply,mul_comm]
  have hGauss (x) : IsGaussianState (R x) x.ofLp V := by
    apply gaussianAt_of_characteristic _ _ _ hρ.1.2.1
    intro ξ
    have hc := cj_char (ket_nuc ψ) (meanIdx x) ξ
    rw [hm,hρ.2 ξ] at hc
    change oscillatorCharacteristic (matOf _) ξ = _
    rw [hc, ← Complex.exp_add]
    congr 1
    simp [meanForm,meanIdx,quadrature,add_comm]
  let b := (2*Real.pi)^n
  have hb : 0 < b := by dsimp [b]; positivity
  have hint (i j) : Integrable (fun x => (R x).coefficients i j) := by
    simp_rw [hcoef]
    exact (frame ψ h1 i j).1
  have hframe (i j) : ∫ x, (R x).coefficients i j = (b : ℂ) * (1 : Matrix _ _ ℂ) i j := by
    simp_rw [hcoef]
    exact (frame ψ h1 i j).2
  obtain ⟨P,hP⟩ := povm_of_resolution R b hb hint hframe
  exact ⟨P,R,hGauss,fun B _ i j => hP B i j⟩

end
end GaussianSeedPOVM

end

section

open GaussianLearningKL GaussianLearningKL.Fock GaussianSeedPOVM
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open LogLogJam LogLogJam.Supplement BosonicResources BosonicLearn
open scoped Matrix ENNReal
namespace OneModeTomography
noncomputable section
abbrev J := Fin 1 ⊕ Fin 1
def slot : J ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := fun i => if i=0 then Sum.inl 0 else Sum.inr 0
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def packed (A : Matrix (Fin 2) (Fin 2) ℝ) := A.submatrix slot slot

private theorem tanh_half_log (L : ℝ) (hL : 0 < L) :
    Real.tanh (Real.log L/2) = (L-1)/(L+1) := by
  let r := Real.log L/2
  have e2 : Real.exp r * Real.exp r = L := by
    rw [← Real.exp_add, show r+r=Real.log L by dsimp [r]; ring, Real.exp_log hL]
  change Real.tanh r = _
  rw [Real.tanh_eq, Real.exp_neg]
  have hx := Real.exp_pos r
  have hden : 0 < Real.exp r + (Real.exp r)⁻¹ := by positivity
  field_simp
  nlinarith [e2]

private theorem squeezed_state (L θ : ℝ) (hL : 1 ≤ L) :
    ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ 0 (packed ((1/2 : ℝ) • Vsq L θ)) := by
  let r := Real.log L/2
  have hr : 0 ≤ r := div_nonneg (Real.log_nonneg hL) (by norm_num)
  obtain ⟨ρ,hρ,_⟩ := squeezed_fock_realization r θ hr
  refine ⟨ρ,?_⟩
  have h := hρ.2
  unfold IsGaussQP at h
  have hm : (Matrix.of fun _ _ : Fin 1 => (Real.tanh r : ℂ) * Complex.exp ((2*θ : ℝ)*Complex.I)) =
      ((((L-1)/(L+1) : ℝ) * Complex.exp (2*θ*Complex.I)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [r,tanh_half_log L (by linarith : 0<L)]
  have hcov : (1/2:ℝ) • qpMat (VsqK L θ 1) = packed ((1/2:ℝ) • Vsq L θ) := by
    ext i j
    cases i with
    | inl i => cases j with
               | inl j => fin_cases i; fin_cases j; simp [packed,slot,qpMat,qpIdx,VsqK,Matrix.kroneckerMap_apply]
               | inr j => fin_cases i; fin_cases j; simp [packed,slot,qpMat,qpIdx,VsqK,Matrix.kroneckerMap_apply]
    | inr i => cases j with
               | inl j => fin_cases i; fin_cases j; simp [packed,slot,qpMat,qpIdx,VsqK,Matrix.kroneckerMap_apply]
               | inr j => fin_cases i; fin_cases j; simp [packed,slot,qpMat,qpIdx,VsqK,Matrix.kroneckerMap_apply]
  rw [hm,(lemma_4_8 L θ hL 1).2,hcov] at h
  simpa only [show (qpVec (0 : Q 1 → ℝ)) = 0 by funext i; cases i <;> rfl] using h

private theorem rotate_pure (a b c : ℝ) (ha : 0<a) (hc : 0<c) (hd : a*c-b^2=1/4) :
    ∃ L θ : ℝ, 1 ≤ L ∧ (1/2 : ℝ) • Vsq L θ = !![a,b;b,c] := by
  let z : ℂ := ⟨a-c,2*b⟩
  let R := ‖z‖
  let θ := z.arg/2
  let L := a+c+R
  have hnorm : R^2=(a-c)^2+(2*b)^2 := by
    rw [show R^2=Complex.normSq z from Complex.sq_norm _]
    dsimp [z,Complex.normSq]
    ring
  have h1 : 1 ≤ a+c := by nlinarith [sq_nonneg (a-c),sq_nonneg b]
  have hL : 1 ≤ L := by dsimp [L,R]; linarith [norm_nonneg z]
  have hInv : L⁻¹=a+c-R := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [L]
    nlinarith
  have h2 : 2*θ=z.arg := by dsimp [θ]; ring
  have hCS := Real.sin_sq_add_cos_sq θ
  have hcos := Complex.norm_mul_cos_arg z
  have hsin := Complex.norm_mul_sin_arg z
  change R*Real.cos z.arg = a-c at hcos
  change R*Real.sin z.arg = 2*b at hsin
  rw [← h2, Real.cos_two_mul] at hcos
  rw [← h2, Real.sin_two_mul] at hsin
  refine ⟨L,θ,hL,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Vsq,rot,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,smul_eq_mul,hInv,L] <;> norm_num <;>
    nlinarith [congrArg (R*·) hCS,congrArg ((a+c)*·) hCS]

/-- Every real, one-mode, positive definite covariance of determinant 1/4 is a
physically realizable pure seed. This includes arbitrary shears and rotations. -/
theorem pure_seed2 {a b c : ℝ} (ha : 0<a) (hc : 0<c) (hdet : a*c-b^2=1/4) :
    ∃ P : FockPOVM (Occupation (Fin 1)) (Coord 1), IsGaussianMeasurement P (packed !![a,b;b,c]) := by
  obtain ⟨L,θ,hL,he⟩ := rotate_pure a b c ha hc hdet
  obtain ⟨ρ,hρ⟩ := squeezed_state L θ hL
  rw [he] at hρ
  apply exists_of_pure ρ _ hρ
  apply (pure_iff_det ρ 0 _ hρ).mpr
  simpa [packed,Matrix.det_submatrix_equiv_self,Matrix.det_fin_two,pow_two] using hdet

end
end OneModeTomography

end

section

open Matrix
open scoped Matrix ENNReal
namespace OneModeTomography
noncomputable section

def shear (a s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,a*s;a*s,a*s^2+1/(4*a)]

def flip (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)

private theorem shear_quad (a s : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (shear a s *ᵥx) = a*(x 0+s*x 1)^2+(1/(4*a))*(x 1)^2 := by
  simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem pick_shape (D : ℕ) (hD : 0<D) (d r : ℝ)
    (ha : (D : ℝ)/2 ≤ d) (hcap : d ≤ 2*D) (hr : |r|≤1) :
    ∃ k : Fin (2*D+1), |((k : ℝ)/D-1)-r| ≤ 1/(D:ℝ) := by
  have hDp : (0:ℝ)<D := by exact_mod_cast hD
  let a := (r+1)*(D:ℝ)
  have ha0 : 0≤a := by dsimp [a]; exact mul_nonneg (by linarith [(abs_le.mp hr).1]) hDp.le
  have ha1 : a ≤ 2*D := by dsimp [a]; gcongr; linarith [(abs_le.mp hr).2]
  have hk : ⌊a⌋₊ ≤ 2*D := by
    exact_mod_cast ((Nat.floor_le ha0).trans ha1)
  let k : Fin (2*D+1) := ⟨⌊a⌋₊,by omega⟩
  refine ⟨k,?_⟩
  have hfloor := Nat.floor_le ha0
  have hceil := Nat.lt_floor_add_one a
  change |(⌊a⌋₊:ℝ)/D-1-r| ≤ _
  dsimp [a] at hfloor hceil
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private theorem sandwich {d r e a s : ℝ} (hd : 0<d) (ha : 0<a)
    (ha1 : a≤d) (ha2 : d≤4*a) (hdet : 1/4 ≤ d*e)
    (hs : |s-r| ≤ 1/(2*a)) :
    ((16:ℝ) • (!![d,d*r;d*r,d*r^2+e] : Matrix (Fin 2) (Fin 2) ℝ) - shear a s).PosSemidef := by
  have hh : ((16:ℝ) • (!![d,d*r;d*r,d*r^2+e] : Matrix (Fin 2) (Fin 2) ℝ) - shear a s).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [shear,Matrix.conjTranspose_apply]
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hh, fun x => ?_⟩
  simp only [Pi.star_def,star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,shear_quad]
  have hq : x ⬝ᵥ ((!![d,d*r;d*r,d*r^2+e] : Matrix (Fin 2) (Fin 2) ℝ)*ᵥx) =
      d*(x 0+r*x 1)^2 + e*(x 1)^2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hq]
  have hs2 : (s-r)^2 ≤ (1/(2*a))^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hs 2)
  have herr : 2*a*(s-r)^2+1/(4*a) ≤ 16*e := by
    have hbase : 2*a*(1/(2*a))^2+1/(4*a)=3/(4*a) := by field_simp; ring
    have h1 : 3/(4*a) ≤ 3/d := by gcongr
    have h2 : 3/d ≤ 16*e := by rw [div_le_iff₀ hd]; nlinarith
    calc 2*a*(s-r)^2+1/(4*a) ≤ 2*a*(1/(2*a))^2+1/(4*a) := by gcongr
      _ = _ := hbase
      _ ≤ _ := h1.trans h2
  let X := x 0+r*x 1
  let Y := (s-r)*x 1
  have ex : x 0+s*x 1 = X+Y := by dsimp [X,Y]; ring
  have hsq : (X+Y)^2 ≤ 2*X^2 + 2*Y^2 := by nlinarith [sq_nonneg (X-Y)]
  have H1 := mul_le_mul_of_nonneg_left hsq ha.le
  have H2 := mul_le_mul_of_nonneg_right herr (sq_nonneg (x 1))
  have H3 := mul_le_mul_of_nonneg_right ha1 (sq_nonneg X)
  rw [ex]
  change 0 ≤ 16*(d*X^2+e*(x 1)^2) - (a*(X+Y)^2+1/(4*a)*(x 1)^2)
  have YY : Y^2=(s-r)^2*(x 1)^2 := mul_pow .. 
  rw [YY] at H1
  nlinarith [mul_pos hd (by positivity : 0 < X^2+1),mul_nonneg hd.le (sq_nonneg X)]

/-- A dyadic pivot scale and a mesh of O(D) slopes suffice to dominate a
one-mode seed by a universal multiple of a given covariance. -/
theorem shear_cover (D : ℕ) (hD : 0<D) (d b c : ℝ)
    (hd : 0<d) (hcd : c≤d) (hdet : 1/4 ≤ d*c-b^2)
    (ha : (D:ℝ)/2≤d) (hcap : d≤2*D) :
    ∃ k : Fin (2*D+1), ((16:ℝ) • (!![d,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ) -
      shear (D/2) ((k:ℝ)/D-1)).PosSemidef := by
  have hDp : (0:ℝ)<D := by exact_mod_cast hD
  let r := b/d
  let e := c-d*r^2
  have habs : |r|≤1 := by
    rw [abs_le]
    constructor
    · exact (le_div_iff₀ hd).mpr (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hcd),sq_nonneg (b+d)])
    · exact (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hcd),sq_nonneg (b-d)])
  obtain ⟨k,hk⟩ := pick_shape D hD d r ha hcap habs
  refine ⟨k,?_⟩
  have he : d*e=d*c-b^2 := by dsimp [e,r]; field_simp
  have hh := sandwich hd (show 0<(D:ℝ)/2 by positivity) ha (by linarith) (show 1/4 ≤ d*e by rw [he]; exact hdet)
    (show |(k:ℝ)/D-1-r|≤1/(2*((D:ℝ)/2)) by rw [show 2*((D:ℝ)/2)=(D:ℝ) by ring]; exact hk)
  have hbr : d*r=b := by dsimp [r]; field_simp
  simpa [e,hbr] using hh

end
end OneModeTomography

end

section

open GaussianSeedPOVM BosonicResources BosonicLearn
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open scoped Matrix ENNReal
namespace OneModeTomography
noncomputable section

private def layers (E : ℝ) := Nat.log 2 ⌈2*E⌉₊ + 1
private abbrev Shape (m : ℕ) := Σ j : Fin m, Fin (2*(2:ℕ)^j.val+1)
private abbrev Settings (E : ℝ) := Shape (layers E) × Bool

private theorem sum_dyadic (m : ℕ) : (∑ j : Fin m, 2^(j:ℕ))+1=2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last]
    omega

private theorem count (E : ℝ) (hE : 2≤E) : (Fintype.card (Settings E) : ℝ) ≤ 36*E := by
  let m := layers E
  have hpos j : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hsum : (∑ j : Fin m, (2*2^(j:ℕ)+1)) ≤ 3*(2:ℕ)^m := by
    calc (∑ j : Fin m, (2*2^(j:ℕ)+1)) ≤ ∑ j : Fin m, 3*2^(j:ℕ) := Finset.sum_le_sum fun j _ => by have hs := hpos (j:ℕ); omega
      _ ≤ _ := by rw [← Finset.mul_sum]; have := sum_dyadic m; omega
  have hc : Fintype.card (Settings E) ≤ 6*(2:ℕ)^m := by
    change Fintype.card (Shape m × Bool) ≤ _
    simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,Fintype.card_bool]
    omega
  have hceil := Nat.ceil_lt_add_one (show 0≤2*E by linarith)
  have hceilpos : 0 < ⌈2*E⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hd := Nat.pow_log_le_self 2 hceilpos.ne'
  have hpow : (2:ℕ)^m ≤ 2*⌈2*E⌉₊ := by dsimp [m,layers]; rw [pow_succ]; omega
  have H : Fintype.card (Settings E) ≤ 12*⌈2*E⌉₊ := by omega
  have hr : (Fintype.card (Settings E):ℝ) ≤ 12*(⌈2*E⌉₊:ℝ) := by exact_mod_cast H
  linarith

private theorem dyadic_scale (E d : ℝ) (hE : 2≤E) (hd : 1/2≤d) (hcap : d≤E) :
    ∃ j : Fin (layers E), ((2^(j.val):ℕ):ℝ)/2 ≤ d ∧ d ≤ 2*(2^(j.val):ℕ) := by
  let m := ⌊2*d⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm' : m ≤ ⌈2*E⌉₊ := by
    exact_mod_cast (Nat.floor_le (by linarith : 0≤2*d)).trans ((by linarith : 2*d≤2*E).trans (Nat.le_ceil _))
  let j := Nat.log 2 m
  have hj : j<layers E := Nat.lt_succ_of_le (Nat.log_monotone hm')
  refine ⟨⟨j,hj⟩,?_,?_⟩
  · have hl : (2^j:ℕ)≤ m := Nat.pow_log_le_self 2 (by omega)
    have hc : ((2^j:ℕ):ℝ) ≤ m := by exact_mod_cast hl
    change ((2^j:ℕ):ℝ)/2≤d
    have h := Nat.floor_le (by linarith : 0≤2*d)
    change (m:ℝ)≤_ at h
    linarith
  · have hl := Nat.lt_pow_succ_log_self (by decide : 1<2) m
    rw [pow_succ] at hl
    have hr : (m:ℝ)+1≤(2^j:ℕ)*2 := by exact_mod_cast hl
    have h := Nat.lt_floor_add_one (2*d)
    change 2*d<(m:ℝ)+1 at h
    change d≤2*((2^j:ℕ):ℝ)
    linarith

private def raw {E : ℝ} (g : Settings E) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D : ℕ := 2^g.1.1.val
  let S := shear (D/2) ((g.1.2:ℝ)/D-1)
  if g.2 then flip S else S

private theorem physical (E : ℝ) (g : Settings E) :
    ∃ P : FockPOVM (Occupation (Fin 1)) (Coord 1), IsGaussianMeasurement P (packed (raw g)) := by
  let D : ℕ := 2^g.1.1.val
  let a := (D:ℝ)/2
  let s := (g.1.2:ℝ)/D-1
  let c := a*s^2+1/(4*a)
  have ha : 0<a := by dsimp [a,D]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hd : a*c-(a*s)^2=1/4 := by dsimp [c]; field_simp; ring
  change ∃ P, IsGaussianMeasurement P (packed (if g.2 then flip (shear a s) else shear a s))
  cases h : g.2
  · exact pure_seed2 ha hc hd
  · have he : flip (shear a s) = !![c,a*s;a*s,a] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [flip,shear,Equiv.swap_apply_def,c]
    change ∃ P, IsGaussianMeasurement P (packed (flip (shear a s)))
    rw [he]
    apply pure_seed2 hc ha
    nlinarith

private theorem cover_pivot {E : ℝ} (hE : 2≤E) (d b c : ℝ) (hd : 0<d) (hd' : d≤E)
    (hcd : c≤d) (hdet : 1/4 ≤ d*c-b^2) :
    ∃ g : Shape (layers E), ((16:ℝ) • (!![d,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ) -
      raw (g,false)).PosSemidef := by
  have hhalf : 1/2≤d := by nlinarith [mul_nonneg (sub_nonneg.mpr hcd) hd.le,sq_nonneg b]
  obtain ⟨j,hlo,hhi⟩ := dyadic_scale E d hE hhalf hd'
  obtain ⟨k,hk⟩ := shear_cover (2^(j:ℕ)) (by positivity) d b c hd hcd hdet hlo hhi
  exact ⟨⟨j,k⟩,hk⟩

theorem seed_cover (E : ℝ) (hE : 2≤E) :
    ∃ (K : ℕ) (V : Fin K → Matrix J J ℝ), 0<K ∧ (K:ℝ)≤36*E ∧
      (∀ j, ∃ P : FockPOVM (Occupation (Fin 1)) (Coord 1), IsGaussianMeasurement P (V j)) ∧
      ∀ S : Matrix J J ℝ, S.PosDef → (E • (1 : Matrix J J ℝ) - S).PosSemidef → 1/4 ≤ S.det →
        ∃ j, ((16:ℝ) • S - V j).PosSemidef := by
  let G := Settings E
  let K := Fintype.card G
  let e := Fintype.equivFin G
  have hK : 0<K := by
    have hL : 0<layers E := by dsimp [layers]; omega
    have : Nonempty G := ⟨(⟨⟨0,hL⟩,⟨0,by positivity⟩⟩,false)⟩
    exact Fintype.card_pos
  refine ⟨K,fun j => packed (raw (e.symm j)),hK,count E hE,fun j => physical E _,?_⟩
  intro S hS hcap hdet
  let A := S.submatrix slot.symm slot.symm
  have hA : A.PosDef := hS.submatrix slot.symm.injective
  let d := A 0 0
  let b := A 0 1
  let c := A 1 1
  have hsym : A 1 0=b := by exact congrFun (congrFun hA.isHermitian.eq 0) 1
  have he : A=!![d,b;b,c] := by ext i j; fin_cases i <;> fin_cases j <;> first | exact hsym | rfl
  have hAdet : A.det=S.det := Matrix.det_submatrix_equiv_self slot.symm S
  have hdet' : 1/4 ≤ d*c-b^2 := by rw [← hAdet,he,Matrix.det_fin_two] at hdet; simpa [pow_two] using hdet
  have hd : 0<d := hA.diag_pos (i:=0)
  have hc : 0<c := hA.diag_pos (i:=1)
  have hE0 : d ≤ E := by
    have h := hcap.diag_nonneg (i:=slot.symm 0)
    simpa [d,A,Matrix.smul_apply] using h
  have hE1 : c ≤ E := by
    have h := hcap.diag_nonneg (i:=slot.symm 1)
    simpa [c,A,Matrix.smul_apply] using h
  have cover : ∃ g : G, ((16:ℝ) • A - raw g).PosSemidef := by
    by_cases hcd : c≤d
    · obtain ⟨g,hg⟩ := cover_pivot hE d b c hd hE0 hcd hdet'
      exact ⟨(g,false),he ▸ hg⟩
    · obtain ⟨g,hg⟩ := cover_pivot hE c b d hc hE1 (le_of_not_ge hcd) (by nlinarith [hdet'])
      refine ⟨(g,true),?_⟩
      have h := hg.submatrix (Equiv.swap (0:Fin 2) 1)
      convert h using 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [he,raw,flip,Equiv.swap_apply_def,Matrix.submatrix,Matrix.smul_apply]
  obtain ⟨g,hg⟩ := cover
  refine ⟨e g,?_⟩
  change ((16:ℝ) • S-packed (raw (e.symm (e g)))).PosSemidef
  rw [e.symm_apply_apply]
  have h := hg.submatrix slot
  simpa [A,packed,Matrix.submatrix_sub,Matrix.submatrix_smul,Matrix.submatrix_submatrix] using h

end
end OneModeTomography

end

section

open Matrix
open scoped Matrix
namespace OneModeTomography
noncomputable section

def quad {d : Type} [Fintype d] (S : Matrix d d ℝ) (x : d → ℝ) := x ⬝ᵥ S*ᵥx

theorem q_nonneg {d : Type} [Fintype d] {M : Matrix d d ℝ} (h : M.PosSemidef) (x : d → ℝ) :
    0 ≤ quad M x := by simpa [quad] using h.dotProduct_mulVec_nonneg x

theorem q_pos {d : Type} [Fintype d] {M : Matrix d d ℝ} (h : M.PosDef) (x : d → ℝ) (hx : x≠0) :
    0<quad M x := by simpa [quad] using h.dotProduct_mulVec_pos hx

theorem qinv_cs {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℝ}
    (hS : S.PosDef) (u x : d → ℝ) : (u ⬝ᵥ x)^2  ≤  quad S⁻¹ u * quad S x := by
  by_cases hx : x=0
  · simp [hx,quad]
  let v := S⁻¹ *ᵥ u
  let a := u ⬝ᵥ x
  let b := quad S x
  have hb : 0<b := q_pos hS x hx
  have hv : S*ᵥv=u := by simp [v,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
  have hc : v ⬝ᵥ S*ᵥx = a := by
    rw [← Matrix.dotProduct_transpose_mulVec]
    have hST : Sᵀ=S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
    rw [hST]
    simpa [a,dotProduct_comm] using
      congrArg (fun y => x ⬝ᵥ y) hv
  have hq := q_nonneg hS.posSemidef (b • v-a • x)
  simp only [quad, Matrix.mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,hv,hc,dotProduct_comm x u] at hq
  change a^2  ≤  quad S⁻¹ u * b
  have hq' : 0  ≤  b*(b*quad S⁻¹ u - a*a) - a*(b*a-a*b) := by
    simpa only [a,b,v,quad,dotProduct_comm v u,mul_sub] using hq
  nlinarith [nonneg_of_mul_nonneg_left (by nlinarith : 0 ≤ (b*quad S⁻¹ u - a*a)*b) hb]

private theorem scalar_bounds (z s v t a : ℝ) (hz : 0<z) (hz' : z  ≤  1/1000) (hs : 0 ≤ s)
    (hv : 0 ≤ v) (hv' : v ≤ 16*s)
    (ht : 0 ≤ t)
    (h₁ : (1-z)*(s+v) ≤ a) (h₂ : a ≤ (1+z)*(s+v))
    (h₃ : (1-2*z)*(t+v) ≤ a) (h₄ : a ≤ (1+2*z)*(t+v)) :
    s  ≤  (1+136*z)*t ∧ (1+136*z)*t  ≤  (1+250*z)*s ∧ t+v  ≤  20*s := by
  have hnear1 : s-68*z*s  ≤  t := by
    by_contra! h
    have hbad := mul_lt_mul_of_pos_left h (by linarith : 0<1+2*z)
    nlinarith [mul_le_mul_of_nonneg_left hv' hz.le, mul_nonneg (sq_nonneg z) hs]
  have hnear2 : t  ≤  s+68*z*s := by
    by_contra! h
    have hbad := mul_lt_mul_of_pos_left h (by linarith : 0<1-2*z)
    nlinarith [mul_le_mul_of_nonneg_left hv' hz.le, mul_nonneg (mul_nonneg hz.le (by linarith : 0 ≤ 1-8*z)) hs]
  have lo := mul_le_mul_of_nonneg_left hnear1 (by linarith : 0 ≤ 1+136*z)
  have hi := mul_le_mul_of_nonneg_left hnear2 (by linarith : 0 ≤ 1+136*z)
  have ZZ := mul_nonneg (mul_nonneg hz.le (by linarith : 0 ≤ 1-1000*z)) hs
  have ZZ' := mul_nonneg (by linarith : 0 ≤ 1-1000*z) hs
  constructor
  · nlinarith [mul_nonneg hz.le hs]
  · constructor <;> nlinarith [mul_nonneg hz.le hs]

def outer {d : Type} (u : d → ℝ) := Matrix.vecMulVec u u

theorem q_lin {d : Type} [Fintype d] (A B : Matrix d d ℝ) (c : ℝ) (x : d → ℝ) :
    quad (c • A - B) x = c*quad A x - quad B x := by
  simp [quad,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul]

theorem q_sum {d : Type} [Fintype d] (A B : Matrix d d ℝ) (x : d → ℝ) :
    quad (A+B) x = quad A x + quad B x := by simp [quad,Matrix.add_mulVec,dotProduct_add]

theorem q_diff {d : Type} [Fintype d] (A B : Matrix d d ℝ) (x : d → ℝ) :
    quad (A-B) x = quad A x - quad B x := by simp [quad,Matrix.sub_mulVec,dotProduct_sub]

theorem q_scale {d : Type} [Fintype d] (A : Matrix d d ℝ) (c : ℝ) (x : d → ℝ) :
    quad (c • A) x = c*quad A x := by simp [quad,Matrix.smul_mulVec,dotProduct_smul]

theorem q_outer {d : Type} [Fintype d] (u x : d → ℝ) :
    quad (outer u) x = (u ⬝ᵥ x)^2 := by simp [quad,outer,Matrix.vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x u,sq]

theorem outer_herm {d : Type} (u : d → ℝ) : (outer u).IsHermitian := by
  ext i j; simp [outer,Matrix.conjTranspose_apply,Matrix.vecMulVec,mul_comm]

/-- The empirical covariance has to fit both the candidate and the truth. At a
setting whose seed is no larger than 16 S, this certifies relative covariance
and Mahalanobis error of the candidate, uniformly in the squeezing. -/
theorem consistency {d : Type} [Fintype d] [DecidableEq d] (S T V A : Matrix d d ℝ)
    (m m' e : d → ℝ) (z : ℝ) (hz : 0<z) (hz' : z ≤ 1/1000)
    (hS : S.PosDef) (hT : T.PosSemidef) (hV : V.PosSemidef)
    (hV' : ((16:ℝ) • S - V).PosSemidef)
    (h₁ : (A - (1-z) • (S+V)).PosSemidef) (h₂ : ((1+z) • (S+V)-A).PosSemidef)
    (h₃ : (A - (1-2*z) • (T+V)).PosSemidef) (h₄ : ((1+2*z) • (T+V)-A).PosSemidef)
    (hm : (z^2 • (S+V)-outer (e-m)).PosSemidef)
    (hm' : ((2*z)^2 • (T+V)-outer (e-m')).PosSemidef) :
    (((1+136*z) • T - S).PosSemidef ∧
      ((1+250*z) • S - (1+136*z) • T).PosSemidef) ∧
      quad S⁻¹ (m'-m)  ≤  200*z^2 := by
  have hbounds (x : d→ℝ) := scalar_bounds z (quad S x) (quad V x) (quad T x) (quad A x)
    hz hz' (q_nonneg hS.posSemidef _) (q_nonneg hV _)
    (by have := q_nonneg hV' x; rw [q_lin] at this; linarith)
    (q_nonneg hT _)
    (by have := q_nonneg h₁ x; rw [q_diff,q_scale,q_sum] at this; linarith)
    (by have := q_nonneg h₂ x; rw [q_lin,q_sum] at this; linarith)
    (by have := q_nonneg h₃ x; rw [q_diff,q_scale,q_sum] at this; linarith)
    (by have := q_nonneg h₄ x; rw [q_lin,q_sum] at this; linarith)
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (hT.isHermitian.smul (by simp [IsSelfAdjoint])).sub hS.isHermitian
    · intro x; simp only [Pi.star_def,star_trivial]; change 0 ≤ quad _ x
      rw [q_lin]; linarith [(hbounds x).1]
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (hS.isHermitian.smul (by simp [IsSelfAdjoint])).sub (hT.isHermitian.smul (by simp [IsSelfAdjoint]))
    · intro x; simp only [Pi.star_def,star_trivial]; change 0 ≤ quad _ x
      rw [q_lin,q_scale]; linarith [(hbounds x).2.1]
  · let u := m'-m
    let x := S⁻¹*ᵥu
    have hb := (hbounds x).2.2
    have h1 := q_nonneg hm x
    have h2 := q_nonneg hm' x
    rw [q_lin,q_sum,q_outer] at h1 h2
    have h3 := q_nonneg hV' x
    rw [q_lin] at h3
    have hdiff : u ⬝ᵥx = (e-m) ⬝ᵥ x - (e-m') ⬝ᵥ x := by
      simp [u,sub_dotProduct]
    have htail : (u ⬝ᵥ x)^2  ≤  200*z^2*quad S x := by
      rw [hdiff]
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg z),
        mul_le_mul_of_nonneg_left (show quad V x ≤ 16*quad S x by linarith) (sq_nonneg z),
        sq_nonneg (((e-m)⬝ᵥx)+((e-m')⬝ᵥx)), mul_nonneg (sq_nonneg z) (q_nonneg hS.posSemidef x)]
    have hx : S*ᵥx = u := by simp [x, Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
    have eqQ : quad S x = u ⬝ᵥ x := by rw [quad,hx,dotProduct_comm]
    rw [eqQ] at htail
    change u ⬝ᵥ x  ≤  _
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (by nlinarith [sq_nonneg z] : 0<u ⬝ᵥ x)]

end
end OneModeTomography

end

section

open OneModeTomography GaussianSeedPOVM
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped Matrix ENNReal
namespace OneModeTomography
noncomputable section

def empiricalMean {T : ℕ} (Y : Fin T → Coord 1) : J → ℝ :=
  fun i => (1/(T:ℝ))*∑ j, Y j i

def empiricalCov {T : ℕ} (Y : Fin T → Coord 1) : Matrix J J ℝ :=
  Matrix.of fun a b => (1/(T:ℝ))*∑ j, (Y j a-empiricalMean Y a)*(Y j b-empiricalMean Y b)

def Good {T : ℕ} (μ : J→ℝ) (C : Matrix J J ℝ) (δ : ℝ) (Y : Fin T→ Coord 1) : Prop :=
  (empiricalCov Y - (1-δ) • C).PosSemidef ∧ ((1+δ) • C - empiricalCov Y).PosSemidef ∧
    (δ^2 • C - outer (empiricalMean Y - μ)).PosSemidef

theorem closed_psd {ι : Type} [Fintype ι] : IsClosed {M : Matrix ι ι ℝ | M.PosSemidef} := by
  have h : {M : Matrix ι ι ℝ | M.PosSemidef} =
      {M | M.conjTranspose = M} ∩ ⋂ x : ι → ℝ, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact Matrix.posSemidef_iff_dotProduct_mulVec
  rw [h]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) (isClosed_iInter fun x => ?_)
  refine isClosed_le continuous_const ?_
  simp only [dotProduct,Matrix.mulVec]; fun_prop

theorem continuous_mean {T : ℕ} : Continuous (empiricalMean (T:=T)) := by
  unfold empiricalMean
  fun_prop

theorem continuous_empCov {T : ℕ} : Continuous (empiricalCov (T:=T)) := by
  unfold empiricalCov empiricalMean
  fun_prop

theorem continuous_outer : Continuous (outer (d:=J)) := by unfold outer Matrix.vecMulVec; fun_prop

theorem good_meas {T : ℕ} (μ : J→ℝ) (C : Matrix J J ℝ) (δ : ℝ) :
    MeasurableSet {Y : Fin T→ Coord 1 | Good μ C δ Y} :=
  ((closed_psd.preimage (continuous_empCov.sub continuous_const)).measurableSet).inter
    (((closed_psd.preimage (continuous_const.sub continuous_empCov)).measurableSet).inter
      ((closed_psd.preimage (continuous_const.sub (continuous_outer.comp
        (continuous_mean.sub continuous_const)))).measurableSet))

theorem outer_bound (C : Matrix J J ℝ) (hC : C.PosDef) (u : J→ℝ) (η : ℝ)
    (hu : quad C⁻¹ u ≤ η) : (η • C - outer u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (hC.isHermitian.smul (by simp [IsSelfAdjoint])).sub (outer_herm _)
  · intro x
    simp only [star_trivial]
    change 0 ≤ quad _ x
    rw [q_lin,q_outer]
    have hx := qinv_cs hC u x
    have := mul_le_mul_of_nonneg_right hu (q_nonneg hC.posSemidef x)
    linarith

theorem block_confidence {T : ℕ} (hT : 1 ≤ T) (t z : ℝ) (ht : 0 ≤ t) (μ : J→ℝ)
    (C : Matrix J J ℝ) (hC : C.PosDef)
    (hmean : (Real.sqrt 2+t)^2/T ≤ z^2)
    (hvar : 2*(Real.sqrt 2+t)/Real.sqrt T + 2*(Real.sqrt 2+t)^2/T ≤ z) :
    1-ENNReal.ofReal (3*Real.exp (-t^2/2)) ≤
      (Measure.pi fun _ : Fin T => multivariateGaussian (WithLp.toLp 2 μ) C) {Y | Good μ C z Y} := by
  refine (gaussian_sample_concentration T hT t ht μ C hC).trans (measure_mono ?_)
  intro Y hY
  let χ := Real.sqrt 2+t
  let ζ := 2*χ/Real.sqrt T+2*χ^2/T
  norm_num only [Nat.cast_one,mul_one] at hY
  change quad C⁻¹ (empiricalMean Y-μ) ≤ χ^2/T ∧ (empiricalCov Y-(1-ζ) • C).PosSemidef ∧
    ((1+ζ) • C-empiricalCov Y).PosSemidef at hY
  have hD := hC.posSemidef.smul (sub_nonneg.mpr (show ζ≤z from hvar))
  refine ⟨?_,?_,outer_bound C hC _ _ (hY.1.trans hmean)⟩
  · convert hY.2.1.add hD using 1
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · convert hY.2.2.add hD using 1
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring

/-- Fixed sample sizes giving simultaneous moment accuracy across K settings. -/
theorem confidence_constants (K : ℕ) (hK : 0<K) (z : ℝ) (hz : 0<z) (hz' : z≤1) :
    ∃ T : ℕ, 1 ≤ T ∧ (T:ℝ) ≤ 1025*(1+Real.log (9*K))/z^2 ∧
      ∀ (μ : J→ℝ) (C : Matrix J J ℝ), C.PosDef →
        1-ENNReal.ofReal (1/(3*K:ℝ)) ≤
          (Measure.pi fun _ : Fin T => multivariateGaussian (WithLp.toLp 2 μ) C)
            {Y | Good μ C z Y} := by
  let g := Real.log (9*(K:ℝ))
  let t := Real.sqrt (2*g)
  let T := ⌈1024*(1+g)/z^2⌉₊
  have hkr : (1:ℝ)≤K := by exact_mod_cast hK
  have hg : 0≤g := Real.log_nonneg (by linarith)
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht2 : t^2=2*g := Real.sq_sqrt (by positivity)
  have hsq : z^2≤1 := by nlinarith [sq_nonneg (1-z),mul_nonneg hz.le (sub_nonneg.mpr hz')]
  have hbig : 1≤1024*(1+g)/z^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hTlo := Nat.le_ceil (1024*(1+g)/z^2)
  change _ ≤ (T:ℝ) at hTlo
  have hT : 1≤T := by exact_mod_cast hbig.trans hTlo
  have hhi := Nat.ceil_lt_add_one (show 0≤1024*(1+g)/z^2 by positivity)
  change (T:ℝ)<_ at hhi
  have htop : (T:ℝ)≤1025*(1+g)/z^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := (lt_div_iff₀ (by positivity : 0<z^2)).mp
      (show (T:ℝ)-1 < 1024*(1+g)/z^2 by linarith)
    nlinarith
  refine ⟨T,hT,htop,fun μ C hC => ?_⟩
  have htail : 3*Real.exp (-t^2/2) = 1/(3*K:ℝ) := by
    rw [ht2,show -(2*g)/2 = -g by ring,Real.exp_neg,Real.exp_log (by positivity : 0<9*(K:ℝ))]
    have hk : (0:ℝ)<K := by exact_mod_cast hK
    field_simp
    ring
  have hTT : (0:ℝ)<T := by exact_mod_cast hT
  have hQ : (Real.sqrt 2 + t)^2 ≤ z^2 * T/16 := by
    have hχ := sq_nonneg (Real.sqrt 2 - t)
    have h0 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h1 := (div_le_iff₀ (by positivity : 0<z^2)).mp hTlo
    nlinarith
  have hm : (Real.sqrt 2+t)^2/T ≤ z^2/16 :=
    (div_le_iff₀ hTT).mpr (by linarith)
  have hs : (Real.sqrt 2+t) ≤ z*Real.sqrt T/4 := by
    have h4 := Real.sq_sqrt hTT.le
    have heq : (z*Real.sqrt T/4)^2=z^2*T/16 := by rw [div_pow,mul_pow,h4]; ring
    apply le_of_sq_le_sq _ (by positivity)
    rwa [heq]
  rw [← htail]
  apply block_confidence hT t z ht μ C hC (by nlinarith [sq_nonneg z])
  have hfac : 2*(Real.sqrt 2 + t)/Real.sqrt T ≤ z/2 := (div_le_iff₀ (Real.sqrt_pos.mpr hTT)).mpr (by linarith)
  rw [show 2 * (Real.sqrt 2+t)^2/(T:ℝ) = 2 * ((Real.sqrt 2+t)^2/T) by ring]
  nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz')]

end
end OneModeTomography

end

section

open OneModeTomography GaussianSeedPOVM
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open scoped Matrix ENNReal
namespace OneModeTomography
noncomputable section

def strict (A : Matrix J J ℝ) := 0 < A (Sum.inl 0) (Sum.inl 0) ∧ 0 < A.det

theorem strict_open : IsOpen {A : Matrix J J ℝ | strict A} :=
  (isOpen_lt (f:=fun _ => (0:ℝ)) (g:=fun A : Matrix J J ℝ => A (Sum.inl 0) (Sum.inl 0)) continuous_const (by fun_prop)).inter
    (isOpen_lt (f:=fun _ => (0:ℝ)) (g:=fun A : Matrix J J ℝ => A.det) continuous_const (by fun_prop))

theorem strict_of_pd {A : Matrix J J ℝ} (h : A.PosDef) : strict A :=
  ⟨h.diag_pos,h.det_pos⟩

theorem psd_of_strict {A : Matrix J J ℝ} (hh : A.IsHermitian) (h : strict A) : A.PosSemidef := by
  let B := A.submatrix slot.symm slot.symm
  have hB : B.IsHermitian := hh.submatrix _
  have hd : 0 < B.det := by rw [show B.det=A.det from Matrix.det_submatrix_equiv_self _ _]; exact h.2
  have h00 : 0 < B 0 0 := by exact h.1
  have h10 : B 1 0 = B 0 1 := congrFun (congrFun hB.eq 0) 1
  have hps : B.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hB
    intro x
    simp only [star_trivial]
    apply nonneg_of_mul_nonneg_right (a:=B 0 0)
    · have eq : B 0 0 * (x ⬝ᵥ B *ᵥ x) =
          (B 0 0*x 0+B 0 1*x 1)^2+B.det*(x 1)^2 := by
        simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two,h10]
        ring
      rw [eq]
      positivity
    · exact h00
  simpa [B,Matrix.submatrix_submatrix] using hps.submatrix slot

def Strong {T : ℕ} (m : J → ℝ) (C : Matrix J J ℝ) (z : ℝ) (Y : Fin T → Coord 1) :=
  strict (empiricalCov Y-(1-z) • C) ∧ strict ((1+z) • C-empiricalCov Y) ∧
    strict (z^2 • C-outer (empiricalMean Y-m))

theorem empirical_herm {T : ℕ} (Y : Fin T → Coord 1) : (empiricalCov Y).IsHermitian := by
  ext i j
  simp [empiricalCov, Matrix.conjTranspose_apply,mul_comm]

theorem strong_good {T : ℕ} (m : J → ℝ) (C : Matrix J J ℝ) (z : ℝ) (Y : Fin T → Coord 1)
    (hC : C.IsHermitian) (h : Strong m C z Y) : Good m C z Y :=
  ⟨psd_of_strict ((empirical_herm _).sub (hC.smul (by simp [IsSelfAdjoint]))) h.1,
    psd_of_strict ((hC.smul (by simp [IsSelfAdjoint])).sub (empirical_herm _)) h.2.1,
    psd_of_strict ((hC.smul (by simp [IsSelfAdjoint])).sub (outer_herm _)) h.2.2⟩

theorem good_strong {T : ℕ} (m : J → ℝ) (C : Matrix J J ℝ) (z : ℝ) (Y : Fin T → Coord 1)
    (hC : C.PosDef) (hz : 0<z) (h : Good m C z Y) : Strong m C (2*z) Y := by
  have hzC := hC.smul hz
  have hzC' := hC.smul (show 0<3*z^2 by positivity)
  refine ⟨strict_of_pd ?_,strict_of_pd ?_,strict_of_pd ?_⟩
  · convert hzC.add_posSemidef h.1 using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · convert hzC.add_posSemidef h.2.1 using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · convert hzC'.add_posSemidef h.2.2 using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring

abbrev Params := (J → ℝ) × Matrix J J ℝ
abbrev Models := {p : Params // ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ p.1 p.2}

theorem strong_param_open {T : ℕ} (Y : Fin T → Coord 1) (V : Matrix J J ℝ) (z : ℝ) :
    IsOpen {p : Models | Strong p.val.1 (p.val.2+V) z Y} := by
  have hS : Continuous (fun p : Models => p.val.2+V) := (continuous_snd.comp continuous_subtype_val).add continuous_const
  have hμ : Continuous (fun p : Models => empiricalMean Y - p.val.1) := continuous_const.sub (continuous_fst.comp continuous_subtype_val)
  exact (strict_open.preimage (continuous_const.sub (hS.const_smul (1-z)))).inter
    ((strict_open.preimage ((hS.const_smul (1+z)).sub continuous_const)).inter
      (strict_open.preimage ((hS.const_smul (z^2)).sub (continuous_outer.comp hμ))))

theorem strong_data_open {T : ℕ} (m : J → ℝ) (C : Matrix J J ℝ) (z : ℝ) :
    IsOpen {Y : Fin T → Coord 1 | Strong m C z Y} :=
  (strict_open.preimage (continuous_empCov.sub continuous_const)).inter
    ((strict_open.preimage (continuous_const.sub continuous_empCov)).inter
      (strict_open.preimage (continuous_const.sub (continuous_outer.comp (continuous_mean.sub continuous_const)))))

end
end OneModeTomography

end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OneModeTomography
noncomputable section

def group {K T : ℕ} (i : Fin (K*T)) : Fin K := (finProdFinEquiv.symm i).1
def block {K T : ℕ} {X : Type} (j : Fin K) (Y : Fin (K*T) → X) (t : Fin T) : X :=
  Y (finProdFinEquiv (j,t))
theorem block_cont {K T : ℕ} {X : Type} [TopologicalSpace X] (j : Fin K) :
    Continuous (@block K T X j) := continuous_pi fun _ => continuous_apply _
theorem block_meas {K T : ℕ} {X : Type} [MeasurableSpace X] (j : Fin K) :
    Measurable (@block K T X j) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem block_map {K T : ℕ} {X : Type} [MeasurableSpace X] (P : Fin K → Measure X)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) :
    MeasurePreserving (@block K T X j) (Measure.pi fun i => P (group i)) (Measure.pi fun _ : Fin T => P j) := by
  classical
  refine ⟨block_meas _, (Measure.pi_eq fun s hs => ?_).symm⟩
  let q (i : Fin K × Fin T) : Set X := if i.1=j then s i.2 else univ
  have he : block (T:=T) (X:=X) j ⁻¹' univ.pi s = univ.pi (fun i => q (finProdFinEquiv.symm i)) := by
    ext Y
    simp only [mem_preimage,mem_univ_pi,mem_pi,mem_univ,true_implies]
    constructor
    · intro h i
      obtain ⟨⟨k,t⟩,rfl⟩ := finProdFinEquiv.surjective i
      simp only [Equiv.symm_apply_apply,q]
      split_ifs with hk
      · subst k; exact h t
      · exact mem_univ _
    · intro h t
      specialize h (finProdFinEquiv (j,t))
      simpa only [Equiv.symm_apply_apply,q,if_pos rfl,block] using h
  rw [Measure.map_apply (block_meas _) (MeasurableSet.univ_pi hs), he, Measure.pi_pi]
  rw [← finProdFinEquiv.prod_comp]
  simp only [group,q,Equiv.symm_apply_apply,Fintype.prod_prod_type]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem all_blocks {K T : ℕ} {X : Type} [MeasurableSpace X] (hK : 0<K)
    (P : Fin K → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (G : Fin K → Set (Fin T → X)) (hG : ∀j, MeasurableSet (G j))
    (hp : ∀ j, 1-ENNReal.ofReal (1/(3*K:ℝ)) ≤ (Measure.pi fun _ : Fin T => P j) (G j)) :
    ENNReal.ofReal (2/3) ≤ (Measure.pi fun i : Fin (K*T) => P (group i)) {Y | ∀j, block j Y ∈ G j} := by
  classical
  let μ := Measure.pi fun i : Fin (K*T) => P (group i)
  let F (j : Fin K) := (@block K T X j) ⁻¹' G j
  have hm j : MeasurableSet (F j) := (block_meas j) (hG j)
  have hpc j : μ (F j)ᶜ ≤ ENNReal.ofReal (1/(3*K:ℝ)) := by
    rw [measure_compl (hm j) (measure_ne_top _ _),measure_univ]
    apply tsub_le_iff_right.mpr
    have h := tsub_le_iff_right.mp (hp j)
    rw [← (block_map P j).measure_preimage (hG j).nullMeasurableSet] at h
    simpa [F,μ,add_comm] using h
  have hc : μ (⋃j, (F j)ᶜ) ≤ ENNReal.ofReal (1/3) := by
    calc μ (⋃j, (F j)ᶜ) ≤ ∑' j, μ (F j)ᶜ := measure_iUnion_le _
      _ ≤ ∑' _ : Fin K, ENNReal.ofReal (1/(3*K:ℝ)) := ENNReal.tsum_le_tsum hpc
      _ = _ := by
        rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hk : (0:ℝ)<K := by exact_mod_cast hK
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hk.le]
        congr 1
        field_simp
  have hmeasure := measure_add_measure_compl (μ:=μ) (MeasurableSet.iInter hm)
  rw [Set.compl_iInter,measure_univ] at hmeasure
  have he : {Y | ∀j, block j Y ∈ G j} = ⋂j, F j := by ext Y; simp [F]
  rw [he]
  change ENNReal.ofReal (2/3) ≤ μ (⋂ j,F j)
  have hsum : ENNReal.ofReal (2/3) + ENNReal.ofReal (1/3) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r:=1/3))).mp
  rw [hsum, ← hmeasure]
  gcongr

end
end OneModeTomography

end

section

open OneModeTomography GaussianSeedPOVM
open MeasureTheory ProbabilityTheory BosonicLearn TopologicalSpace
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open scoped Matrix ENNReal
namespace OneModeTomography
noncomputable section

abbrev Fock1 := State (Occupation (Fin 1))

/-- First acceptable physical Gaussian in a countable dense family. The
inflation is one-sided so the output dominates the target covariance. -/
theorem select_estimator {K T : ℕ} (V : Fin K → Matrix J J ℝ) (hV : ∀ j, (V j).PosSemidef)
    [Nonempty Models] (z : ℝ) (hz : 0<z) (hz' : z ≤ 1/1000)
    (hpd : ∀ {ρ : Fock1} {m : J → ℝ} {S}, IsGaussianState ρ m S → S.PosDef) :
    ∃ est : (Fin (K*T) → Coord 1) → Fock1, Measurable est ∧
      ∀ (ρ : Fock1) (m : J → ℝ) (S : Matrix J J ℝ) (Y : Fin (K*T) → Coord 1),
        IsGaussianState ρ m S → (∃ j, ((16:ℝ) • S - V j).PosSemidef) →
        (∀ j, Good m (S+V j) z (block j Y)) →
        ∃ (m' : J → ℝ) (S' : Matrix J J ℝ), IsGaussianState (est Y) m' S' ∧
          (S'-S).PosSemidef ∧ ((1+250*z) • S-S').PosSemidef ∧
          quad S⁻¹ (m'-m) ≤ 200*z^2 := by
  classical
  letI : SecondCountableTopology (Matrix J J ℝ) := inferInstanceAs (SecondCountableTopology (J → J → ℝ))
  letI : SecondCountableTopology Params := inferInstanceAs (SecondCountableTopology ((J → ℝ) × Matrix J J ℝ))
  let _ : SecondCountableTopology Models := Subtype.secondCountableTopology (s:={p : Params | ∃ ρ : Fock1, IsGaussianState ρ p.1 p.2})
  let p := denseSeq Models
  choose states hs using fun k => (p k).property
  let m k := (p k).val.1
  let S k := (p k).val.2
  have hS k : (S k).PosDef := hpd (hs k)
  have inflate k : ∃ σ : Fock1, IsGaussianState σ (m k) ((1+136*z) • S k) := by
    apply gaussianState_exists_of_le (states k) (m k) (S k) (hs k)
    convert (hS k).posSemidef.smul (show 0 ≤ 136*z by positivity) using 1
    ext i j
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  choose output ho using inflate
  let fits (Y : Fin (K*T) → Coord 1) (k : ℕ) := ∀ j, Strong (m k) (S k+V j) (2*z) (block j Y)
  have hfit (k : ℕ) : MeasurableSet {Y | fits Y k} := by
    simp only [fits,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (block_meas j) (strong_data_open _ _ _).measurableSet
  let ok (Y : Fin (K*T) → Coord 1) (k : ℕ) := fits Y k ∨ ¬ ∃ j, fits Y j
  have hex (Y : Fin (K*T) → Coord 1) : ∃ i, ok Y i := by
    by_cases h : ∃ i, fits Y i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr h⟩
  have hok (i : ℕ) : MeasurableSet {Y | ok Y i} := by
    have e : {Y | ok Y i} = {Y | fits Y i} ∪ (⋃ j, {Y | fits Y j})ᶜ := by ext Y; simp [ok]
    rw [e]
    exact (hfit i).union (MeasurableSet.iUnion hfit).compl
  let chooseIndex (Y : Fin (K*T) → Coord 1) := Nat.find (hex Y)
  refine ⟨fun Y => output (chooseIndex Y),(measurable_of_countable _).comp (measurable_find hex hok),?_⟩
  intro ρ m₀ S₀ Y hρ hcover hgood
  have h₀ := hpd hρ
  let U := {q : Models | ∀ j, Strong q.val.1 (q.val.2 + V j) (2*z) (block j Y)}
  have hU : IsOpen U := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => strong_param_open _ _ _
  have hn : U.Nonempty := ⟨⟨(m₀,S₀),ρ,hρ⟩,fun j =>
    good_strong _ _ _ _ (h₀.add_posSemidef (hV j)) hz (hgood j)⟩
  obtain ⟨a,ha⟩ := (denseRange_denseSeq Models).exists_mem_open hU hn
  let k := chooseIndex Y
  have hf : fits Y k := (Nat.find_spec (hex Y)).resolve_right (fun h => h ⟨a,ha⟩)
  obtain ⟨j,hj⟩ := hcover
  have hfitj := strong_good _ _ _ _ ((hS k).isHermitian.add (hV j).isHermitian) (hf j)
  obtain ⟨⟨hlo,hhi⟩,hm⟩ := consistency S₀ (S k) (V j) (empiricalCov (block j Y))
    m₀ (m k) (empiricalMean (block j Y)) z hz hz' h₀ (hS k).posSemidef (hV j) hj
    (hgood j).1 (hgood j).2.1 hfitj.1 hfitj.2.1 (hgood j).2.2 hfitj.2.2
  exact ⟨m k,(1+136*z) • S k,ho k,hlo,hhi,hm⟩

end
end OneModeTomography

end

section

open MeasureTheory ProbabilityTheory BosonicResources BosonicLearn GaussianSeedPOVM
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity State)
open scoped Matrix ENNReal
namespace OneModeTomography
noncomputable section

def fixedScheme {N : ℕ} (P : Fin N → FockPOVM (Occupation (Fin 1)) (Coord 1))
    (hP : ∀ i, ∃ V, IsGaussianMeasurement (P i) V) : NonadaptiveGaussianScheme 1 N Unit := by
  classical
  refine {
    seedLaw := Measure.dirac ()
    seedLaw_prob := inferInstance
    povm := fun _ i => P i
    povm_gaussian := fun _ i => hP i
    outcome := fun X => if IsDensity X then Kernel.const _ (Measure.pi fun i => (P i).law X) else Kernel.const _ (Measure.dirac 0)
    outcome_markov := ?_
    outcome_born := ?_ }
  · intro X
    split_ifs with h
    · let _ (i : Fin N) : IsProbabilityMeasure ((P i).law X) := (P i).law_prob X h
      infer_instance
    · infer_instance
  · intro X h _
    simp [h]

theorem seed_pos {P : FockPOVM (Occupation (Fin 1)) (Coord 1)} {V : Matrix J J ℝ}
    (h : IsGaussianMeasurement P V) : V.PosDef := by
  obtain ⟨f,hf,_⟩ := h
  exact (gaussian_overlap _ _ _ _ _ _ (hf 0) (hf 0)).1

private theorem budget {K T : ℕ} {E ε : ℝ} (hE : 2 ≤ E) (hε : 0<ε) (hK : 0<K)
    (hK' : (K:ℝ) ≤ 36*E) (hT' : (T:ℝ) ≤ 1025*(1+Real.log (9*K))/(ε/5000)^2) :
    ((K*T:ℕ):ℝ) ≤ (36*1025*(1+(1+Real.log 324)/Real.log 2)*5000^2) * (E*Real.log E/ε^2) := by
  have hKp : (0:ℝ)<K := by exact_mod_cast hK
  have hEp : 0<E := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogE : Real.log 2 ≤ Real.log E := Real.log_le_log (by norm_num) hE
  have h0 : 0 ≤ 1+Real.log 324 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 324); linarith
  have h1 : 1+Real.log 324 ≤ (1+Real.log 324)/Real.log 2*Real.log E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl2]; gcongr
  have hlog : 1+Real.log (9*K) ≤ (1+(1+Real.log 324)/Real.log 2)*Real.log E := by
    have u := Real.log_le_log (by positivity : 0<9*(K:ℝ)) (show 9*(K:ℝ) ≤ 324*E by linarith)
    rw [Real.log_mul (by norm_num) hEp.ne'] at u
    linarith
  push_cast
  calc (K:ℝ)*T ≤ (36*E)*(1025*(1+Real.log (9*K))/(ε/5000)^2) := mul_le_mul hK' hT' (by positivity) (by positivity)
    _ ≤ (36*E)*(1025*((1+(1+Real.log 324)/Real.log 2)*Real.log E)/(ε/5000)^2) := by gcongr
    _ = _ := by ring

/-- The physically constrained estimator, with finite confidence and sample count,
reduced to the one-mode moment-to-trace inequality and uncertainty determinant. -/
theorem upper_of_moments
    (hdet : ∀ {ρ : Fock1} {m : J → ℝ} {S}, IsGaussianState ρ m S → (1:ℝ)/4 ≤ S.det)
    (htrace : ∀ (ρ σ : Fock1) (m m' : J → ℝ) (S T : Matrix J J ℝ) (z : ℝ),
      IsGaussianState ρ m S → IsGaussianState σ m' T → 0<z → z ≤ 1/1000 →
      (T-S).PosSemidef → ((1+250*z) • S-T).PosSemidef → quad S⁻¹ (m'-m) ≤ 200*z^2 →
      traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal (5000*z)) :
    ∃ C : ℝ, 0<C ∧ ∀ E : ℝ, 2 ≤ E → ∀ ε : ℝ, 0<ε → ε<1 →
      ∃ N : ℕ, (N:ℝ) ≤ C*(E*Real.log E/ε^2) ∧
        ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Sch : NonadaptiveGaussianScheme 1 N Λ)
          (est : Kernel (Λ × (Fin N → Coord 1)) Fock1), IsMarkovKernel est ∧
          ∀ (ρ : Fock1) (m : J→ℝ) (S : Matrix J J ℝ), IsGaussianState ρ m S →
            (E • (1 : Matrix J J ℝ)-S).PosSemidef →
            ENNReal.ofReal (2/3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε := by
  classical
  refine ⟨36*1025*(1+(1+Real.log 324)/Real.log 2)*5000^2,by positivity,?_⟩
  intro E hE ε hε hε'
  let z := ε/5000
  have hz : 0<z := by dsimp [z]; positivity
  have hz' : z ≤ 1/1000 := by dsimp [z]; linarith
  obtain ⟨K,V,hK,hK',hf,hcover⟩ := seed_cover E hE
  choose P hP using hf
  have hV j := (seed_pos (hP j)).posSemidef
  have hpd {ρ : Fock1} {m : J → ℝ} {S} (h : IsGaussianState ρ m S) : S.PosDef :=
    (gaussian_overlap ρ ρ m m S S h h).1
  have hmod : Nonempty Models := by
    obtain ⟨f,hf,_⟩ := hP ⟨0,hK⟩
    exact ⟨⟨(_, _), f 0,hf 0⟩⟩
  letI := hmod
  obtain ⟨T,hT,hT',hconf⟩ := confidence_constants K hK z hz (by linarith)
  obtain ⟨D,hD,hD'⟩ := select_estimator (T:=T) V hV z hz hz' hpd
  let Sch := @fixedScheme (K*T) (fun i => P (group i)) (fun i => ⟨V (group i),hP _⟩)
  let est : Kernel (Unit × (Fin (K*T) → Coord 1)) Fock1 := Kernel.deterministic (fun a : Unit × (Fin (K*T) → Coord 1) => D a.2) (hD.comp measurable_snd)
  refine ⟨K*T,budget hE hε hK hK' hT',Unit,inferInstance,Sch,est,inferInstance,?_⟩
  intro ρ m S hρ hcap
  let Q (j : Fin K) := multivariateGaussian (WithLp.toLp 2 m) (S+V j)
  let G (j : Fin K) := {Y : Fin T → Coord 1 | Good m (S+V j) z Y}
  let H := {Y : Fin (K*T) → Coord 1 | ∀j, block j Y ∈ G j}
  have hG j : MeasurableSet (G j) := good_meas _ _ _
  have hH : MeasurableSet H := by
    simp only [H,Set.ofPred_forall]; exact MeasurableSet.iInter fun j => (block_meas j) (hG j)
  have hall : ENNReal.ofReal (2/3) ≤ (Measure.pi fun i : Fin (K*T) => Q (group i)) H :=
    all_blocks hK Q G hG (fun j => hconf m _ ((hpd hρ).add_posSemidef (hV j)))
  have hsuccess (Y : Fin (K*T) → Coord 1) (hY : Y ∈ H) :
      traceDist (D Y).coefficients ρ.coefficients ≤ ENNReal.ofReal ε := by
    obtain ⟨m',S',he,hlo,hhi,hq⟩ := hD' ρ m S Y hρ (hcover S (hpd hρ) hcap (hdet hρ)) hY
    exact (htrace _ _ _ _ _ _ _ hρ he hz hz' hlo hhi hq).trans (ENNReal.ofReal_le_ofReal (by dsimp [z]; linarith))
  have hborn := Sch.outcome_born ρ.coefficients ρ.density ()
  have hq i : (Sch.povm () i).law ρ.coefficients = Q (group i) := gaussian_measurement_law _ _ (hP _) _ _ _ hρ
  simp only [hq] at hborn
  unfold nonadaptiveSuccess
  change _ ≤ ∫⁻ ω, _ ∂Measure.dirac ()
  rw [lintegral_dirac,hborn]
  refine hall.trans ?_
  rw [← lintegral_indicator_one hH]
  apply lintegral_mono
  intro Y
  by_cases hY : Y ∈ H
  · rw [Set.indicator_of_mem hY]
    change 1 ≤ (Measure.dirac (D Y)) {σ | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε}
    exact (Measure.dirac_apply_of_mem (s:={σ : Fock1 | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε}) (hsuccess Y hY)).ge
  · simp [Set.indicator_of_notMem hY]

end
end OneModeTomography

end

section

open BosonicResources BosonicLearn GaussianSeedPOVM
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open scoped Matrix
namespace OneModeTomography
noncomputable section

theorem one_det {ρ : State (Occupation (Fin 1))} {m : J → ℝ} {S : Matrix J J ℝ}
    (hg : IsGaussianState ρ m S) : (1:ℝ)/4 ≤ S.det := by
  let u : J := Sum.inl 0
  let v : J := Sum.inr 0
  let O : Matrix J J ℝ := Matrix.fromBlocks 0 (1:Matrix (Fin 1) (Fin 1) ℝ) (-1) 0
  have hU := VerifiedOneModeUncertainty.proof_of_uncertainty ρ m S hg
  have h := hU.diag_nonneg (i:=u)
  change 0 ≤ S u u - (1:ℝ)/4*(Oᵀ*S⁻¹*O) u u at h
  have he : (Oᵀ*S⁻¹*O) u u = S⁻¹ v v := by
    simp [O,u,v,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.transpose_apply]
  let B := S.submatrix slot.symm slot.symm
  have hdet : B.det = S.det := Matrix.det_submatrix_equiv_self _ _
  have hbi : B⁻¹ 1 1 = S⁻¹ v v := by
    rw [show B⁻¹ = (S⁻¹).submatrix slot.symm slot.symm from Matrix.inv_submatrix_equiv _ _ _]
    rfl
  have hpos := (gaussian_overlap _ _ _ _ _ _ hg hg).1
  have hdiag := hpos.diag_pos (i:=u)
  have hd := hpos.det_pos
  have hinv : S⁻¹ v v = S u u / S.det := by
    rw [← hbi,Matrix.inv_def,Matrix.smul_apply,Matrix.adjugate_fin_two,hdet]
    simp [u,B,slot,div_eq_inv_mul]
  rw [he,hinv] at h
  have hw : 1/4 * S u u ≤ S u u * S.det := by
    apply (div_le_iff₀ hd).mp
    linarith [show 1/4 * (S u u / S.det) = (1/4 * S u u)/S.det by ring]
  exact le_of_mul_le_mul_left (a:=S u u) (by linarith) hdiag

end
end OneModeTomography

end

section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources OneModeTomography

/-- One-mode upper bound for nonadaptive Gaussian tomography. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 2 ≤ E → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ N : ℕ, (N : ℝ) ≤ C * (E * Real.log E / ε ^ 2) ∧
        ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Sch : NonadaptiveGaussianScheme 1 N Λ)
          (est : Kernel (Λ × (Fin N → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (State (Occupation (Fin 1)))),
          IsMarkovKernel est ∧
          ∀ (ρ : State (Occupation (Fin 1))) (μ : Fin 1 ⊕ Fin 1 → ℝ)
              (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
            IsGaussianState ρ μ S →
            (E • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ nonadaptiveSuccess Sch est ρ.coefficients ε  := by
  apply upper_of_moments (fun h => one_det h)
  intro ρ σ m ν S T z hρ hσ hz hz' hlo hhi hm
  exact VerifiedOneModeTransfer.proof_of_transfer ρ σ m ν S T hρ hσ z hz hz' hlo hhi hm

end
