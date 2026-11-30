-- Prove2me | solution 1 for BosonicResources.adaptive_seed_calibration
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T18:47:19.569591+00:00
-- url     : https://prove2.me/submissions/aa6bad90-96ca-4529-b7b4-ae4e771ec224

import Mathlib
import Definitions.hex_86.hex_64.Def_BosonicLearn_sequentialLaw
import Definitions.hex_94.hex_56.Def_BosonicLearn_transcriptLaw
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_71.hex_38.Def_WildeQIT_Schumacher_tensorPow
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_7d.hex_8e.Thm_BosonicLearn_fockPOVM_of_effect
import Theorems.hex_03.hex_cb.Thm_BosonicLearn_gammaFock_basic
import Theorems.hex_0c.hex_be.Thm_BosonicLearn_gammaFock_mul
import Theorems.hex_56.hex_cb.Thm_BosonicLearn_gammaFock_weyl
import Theorems.hex_66.hex_8b.Thm_BosonicLearn_gaussianAt_of_characteristic
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Theorems.hex_0f.hex_6b.Thm_BosonicLearn_gaussian_sample_concentration
import Theorems.hex_c1.hex_a8.Thm_BosonicLearn_isDensity_of_posSemidef
import Theorems.hex_9b.hex_a7.Thm_BosonicLearn_isDensity_prod
import Theorems.hex_dc.hex_78.Thm_BosonicLearn_isDensity_reindex
import Theorems.hex_47.hex_d9.Thm_BosonicLearn_loewner_inv_form_le
import Theorems.hex_e5.hex_ad.Thm_BosonicLearn_vacuum_isGaussianState
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval
import Theorems.hex_8e.hex_48.Thm_LogLogJam_Supplement_squeezed_fock_realization
import Theorems.hex_b7.hex_25.Thm_LogLogJam_lemma_4_8

namespace CalibrationGaussianCovarianceUncertainty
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


end
end GaussianLearningKL.Fock
end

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

theorem _root_.BosonicResources.gaussian_covariance_uncertainty {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hg : IsGaussianState ρ μ S) :
    let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
    (S - (1/4:ℝ) • (Ωᵀ * S⁻¹ * Ω)).PosSemidef := GaussianUncertainty.physical_covariance ρ μ S hg
end CalibrationGaussianCovarianceUncertainty

namespace CalibrationPureCovarianceRealization
section
open BosonicLearn MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne IsDensity)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal
namespace PurePacking
noncomputable section
lemma sum_sq {I : Type} (v : Hilbert I) : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp v.property
  have eq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  have hh := h.hasSum
  rw [← eq] at hh
  simpa using hh

lemma rank_density {I : Type} [Countable I] (v : Hilbert I) (hv : ‖v‖=1) : IsDensity (rankOne v) := by
  have hd (u : I) : (rankOne v u u).re = ‖v u‖^2 := by
    rw [rankOne, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hs : HasSum (fun u => (rankOne v u u).re) 1 := by simpa only [hd,hv,one_pow] using (sum_sq v)
  refine isDensity_of_posSemidef _ ?_ hs.summable hs.tsum_eq
  intro F z
  let x := ∑ i ∈ F, star (z i) * v i
  have eq : ∑ i ∈ F, ∑ j ∈ F, star (z i) * rankOne v i j * z j = x * star x := by
    simp only [x, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [rankOne, star_mul', star_star]; ring
  rw [eq, Complex.star_def, Complex.mul_conj]; exact ⟨rfl, Complex.normSq_nonneg _⟩

end
end PurePacking
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open LogLogJam LogLogJam.Supplement BosonicLearn
open scoped Matrix ENNReal
namespace GaussianLearningKL

noncomputable def baseCov (n : ℕ) (a b : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (a • 1) 0 0 (b • 1)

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

private theorem covariance_zero_phase (n : ℕ) (L : ℝ) :
    (1/2 : ℝ) • qpMat (VsqK L 0 n) = baseCov n (L/2) (L⁻¹/2) := by
  have hr : rot 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rot, Matrix.one_apply]
  have hs : Vsq L 0 = !![L, 0; 0, L⁻¹] := by simp [Vsq, hr]
  ext i j
  cases i <;> cases j <;>
    simp [baseCov, qpMat, qpIdx, VsqK, Matrix.kroneckerMap_apply, hs,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    split_ifs <;> ring

/-- A centered one-mode squeezed vacuum with diagonal physical covariance (L/2,1/(2L)). -/
theorem single_mode_squeezed (L : ℝ) (hL : 1 ≤ L) :
    ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ 0 (baseCov 1 (L/2) (L⁻¹/2)) := by
  let r := Real.log L/2
  have hr : 0 ≤ r := by dsimp [r]; exact div_nonneg (Real.log_nonneg hL) (by norm_num)
  obtain ⟨ρ, hρ, _⟩ := squeezed_fock_realization r 0 hr
  refine ⟨ρ, ?_⟩
  have h := hρ.2
  unfold IsGaussQP at h
  have hm : (Matrix.of fun _ _ : Fin 1 => (Real.tanh r : ℂ) * Complex.exp ((2*0 : ℝ)*Complex.I)) =
      ((((L - 1) / (L + 1) : ℝ) * Complex.exp (2 * (0:ℝ) * Complex.I)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [r, tanh_half_log L (by linarith : 0 < L)]
  rw [hm, (lemma_4_8 L 0 hL 1).2, covariance_zero_phase] at h
  simpa only [show (qpVec (0 : Q 1 → ℝ)) = 0 by funext i; cases i <;> rfl] using h

end GaussianLearningKL
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open BosonicLearn
open scoped ENNReal Matrix ComplexOrder
namespace GaussianLearningKL
noncomputable section
def quadrature {n : ℕ} (x : Fin n × Fin 2) : Fin n ⊕ Fin n :=
  if x.2=0 then Sum.inl x.1 else Sum.inr x.1

def gamma (n : ℕ) (a b : ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i j => 2 * baseCov n a b (quadrature i) (quadrature j)

theorem gamma_symm (n : ℕ) (a b : ℝ) : (gamma n a b).transpose = gamma n a b := by
  have h : (baseCov n a b).transpose = baseCov n a b := by
    simp [baseCov, Matrix.fromBlocks_transpose]
  ext i j
  exact congrArg (2 * ·) (congrFun (congrFun h (quadrature i)) (quadrature j))

theorem variance_base {n : ℕ} (a b : ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (gamma n a b) ξ =
      ∑ i, (2*a*ξ (i,0)^2 + 2*b*ξ (i,1)^2) := by
  simp [varianceForm, Fintype.sum_prod_type, Fin.sum_univ_two, gamma, quadrature,
    baseCov, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, ite_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end GaussianLearningKL
end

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
open PurePacking GaussianLearningKL GaussianLearningKL.Fock BosonicLearn
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne)
open scoped Matrix ENNReal
namespace PurePacking
noncomputable section
def sector (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (m+1)).filter (fun u => ∑i,u i = m)
lemma sector_mem {n m : ℕ} (u : Fin n → ℕ) : u∈sector n m ↔ ∑i,u i=m := by
  unfold sector
  rw [Finset.mem_filter,Fintype.mem_piFinset]
  constructor
  · exact And.right
  · intro h; refine ⟨fun i => ?_,h⟩
    rw [Finset.mem_range, ← h]; exact Nat.lt_succ_of_le (Finset.single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

abbrev Ket (n : ℕ) := Hilbert (Fin n → ℕ)
def fcol {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k : Fin n → ℕ) : Ket n :=
  ∑ j ∈ sector n (∑ i, k i), gammaFock U j k • bv j
lemma fcol_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k j : Fin n → ℕ) : fcol U k j = gammaFock U j k := by
  classical
  unfold fcol
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases he : ∑ i,j i = ∑ i,k i
  · rw [Finset.sum_eq_single j]
    · rw [bv_apply_self,mul_one]
    · intro b _ hne; rw [bv_apply_ne (Ne.symm hne),mul_zero]
    · exact fun hj => (hj ((sector_mem _).mpr he)).elim
  · rw [(gammaFock_basic U j k).1 he]
    apply Finset.sum_eq_zero
    intro b hb
    have hbj : j ≠ b := fun e => he (e ▸ (sector_mem _).mp hb)
    rw [bv_apply_ne hbj,mul_zero]

lemma fcol_inner {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) (j k : Fin n → ℕ) :
    inner ℂ (fcol U j) (fcol U k) = if j=k then 1 else 0 := by
  classical
  have h := gammaFock_mul Uᴴ U j k
  rw [hU, (gammaFock_basic U j k).2.2] at h
  rw [show fcol U j = ∑ i ∈ sector n (∑ a,j a), gammaFock U i j • bv i from rfl,sum_inner,h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_bv_left,fcol_apply,(gammaFock_basic U _ _).2.1]
  rfl

def rotKet {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) : Ket n →ₗᵢ[ℂ] Ket n :=
  (show Orthonormal ℂ (fcol U) by
    classical rw [orthonormal_iff_ite]; exact fun i j => fcol_inner U hU i j).orthogonalFamily.linearIsometry
lemma rot_basis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) (k : Fin n→ℕ) :
    rotKet U hU (bv k) = fcol U k := by
  classical
  unfold rotKet bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

lemma rot_weyl_basis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1)
    (z : Fin n → ℂ) (u v : Fin n → ℕ) :
    inner ℂ (fcol U u) (Dop z (fcol U v)) = Kd (Uᴴ*ᵥz) u v := by
  classical
  unfold fcol
  rw [map_sum,sum_inner]
  have km := gammaFock_weyl U hU z u v
  refine Eq.trans ?_ km
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,inner_smul_right,Dop_bv,inner_bv_left,colV_apply,(gammaFock_basic U _ _).2.1]
  unfold Kd
  rw [Complex.star_def]; ring

/-- Physical passive covariance of the Weyl representation on the full Fock space. -/
theorem rot_weyl {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1)
    (ψ : Ket n) (z : Fin n → ℂ) :
    inner ℂ (rotKet U hU ψ) (Dop z (rotKet U hU ψ)) = inner ℂ ψ (Dop (Uᴴ*ᵥz) ψ) := by
  let V := (rotKet U hU).toContinuousLinearMap
  have eq : V.adjoint ∘L (Dop z).toContinuousLinearMap ∘L V = (Dop (Uᴴ*ᵥz)).toContinuousLinearMap := by
    apply clm_ext
    intro v u
    rw [← inner_bv_left u]
    change inner ℂ (bv u) (V.adjoint (Dop z (V (bv v)))) = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (rotKet U hU (bv u)) (Dop z (rotKet U hU (bv v))) = (Dop (Uᴴ*ᵥz) (bv v)) u
    rw [rot_basis,rot_basis,rot_weyl_basis U hU,Dop_bv,colV_apply]
  have h := DFunLike.congr_fun eq ψ
  change V.adjoint (Dop z (V ψ)) = Dop (Uᴴ*ᵥz) ψ at h
  rw [← h,ContinuousLinearMap.adjoint_inner_right]; rfl

end
end PurePacking
end

section
open PurePacking GaussianLearningKL GaussianLearningKL.Fock BosonicLearn BosonicResources
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory
open scoped Matrix
namespace PurePacking
noncomputable section
abbrev G (n : ℕ) := Fin n ⊕ Fin n
def phaseEquiv (n : ℕ) : (Fin n × Fin 2) ≃ G n where
  toFun := quadrature
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp [quadrature]
  right_inv := by intro i; cases i <;> simp [quadrature]

def realify {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (G n) (G n) ℝ :=
  Matrix.fromBlocks (U.map Complex.re) (-(U.map Complex.im)) (U.map Complex.im) (U.map Complex.re)

def flat {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (i : G n) : ℝ := ξ ((phaseEquiv n).symm i)

lemma var_eq {n : ℕ} (S : Matrix (G n) (G n) ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (fun a b => 2*S (quadrature a) (quadrature b)) ξ =
      2 * (flat ξ ⬝ᵥ (S *ᵥ flat ξ)) := by
  unfold varianceForm dotProduct Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum]
  rw [← (phaseEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (phaseEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flat, Equiv.symm_apply_apply]
  change ξ i * (2 * S (quadrature i) (quadrature j)) * ξ j = 2 * (ξ i * (S (quadrature i) (quadrature j) * ξ j))
  ring

def transform {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) (j : Fin n × Fin 2) : ℝ :=
  ((realify U)ᵀ *ᵥ flat ξ) (quadrature j)

lemma transform_flat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) :
    flat (transform U ξ) = (realify U)ᵀ *ᵥ flat ξ := by
  funext i; change (_ : G n → ℝ) ((phaseEquiv n) ((phaseEquiv n).symm i)) = _; rw [Equiv.apply_symm_apply]

lemma transform_z {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) :
    zetaOf (transform U ξ) = Uᴴ *ᵥ zetaOf ξ := by
  funext j
  have h0 : transform U ξ (j,0) = ∑ k, ((U k j).re*ξ (k,0)+(U k j).im*ξ (k,1)) := by
    simp [transform,Matrix.mulVec,dotProduct,realify,quadrature,flat,phaseEquiv,Finset.sum_add_distrib]
  have h1 : transform U ξ (j,1) = ∑ k, (-(U k j).im*ξ (k,0)+(U k j).re*ξ (k,1)) := by
    simp [transform,Matrix.mulVec,dotProduct,realify,quadrature,flat,phaseEquiv,Finset.sum_add_distrib]
  simp only [zetaOf, h0, h1, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_mul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_div_assoc]; congr 1
  have h := Complex.re_add_im (U i j)
  conv_rhs => rw [← h]
  simp only [star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]

lemma rotate_gaussian {n : ℕ} (ρ : State (Occupation (Fin n))) (ψ : Ket n) (hu : ‖ψ‖=1)
    (hp : ρ.coefficients=rankOne ψ) (S : Matrix (G n) (G n) ℝ)
    (hG : IsGaussianState ρ 0 S) (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) :
    let v := rotKet U hU ψ
    IsGaussianState (⟨rankOne v, rank_density v (by dsimp only [v]; rw [LinearIsometry.norm_map]; exact hu)⟩ :
      State (Occupation (Fin n))) 0 (realify U * S * (realify U)ᵀ) := by
  let v := rotKet U hU ψ
  let ρ' : State (Occupation (Fin n)) := ⟨rankOne v, rank_density v (by simpa [v] using hu)⟩
  let H := realify U
  let S' := H*S*Hᵀ
  change GaussianAt ρ'.coefficients 0 (fun i j => 2 * S' (quadrature i) (quadrature j))
  have hsym : Sᵀ = S := (gaussian_overlap ρ ρ 0 0 S S hG hG).1.1
  have hs' : S'ᵀ=S' := by simp only [S',Matrix.transpose_mul,Matrix.transpose_transpose,hsym,Matrix.mul_assoc]
  refine gaussianAt_of_characteristic ρ' _ _ ?_ (fun ξ => ?_)
  · ext i j; exact congrArg (2*·) (congrFun (congrFun hs' (quadrature i)) (quadrature j))
  · change oscillatorCharacteristic (rankOne v) ξ = _
    rw [ket_char,show v = rotKet U hU ψ from rfl,rot_weyl,← transform_z,← ket_char,← hp]
    rw [hG.2]
    have hv : varianceForm (fun i j => 2 * S (quadrature i) (quadrature j)) (transform U ξ) =
        varianceForm (fun i j => 2 * S' (quadrature i) (quadrature j)) ξ := by
      rw [var_eq,var_eq,transform_flat]
      unfold S' H
      simp only [← Matrix.mulVec_mulVec]
      rw [dotProduct_comm ((realify U)ᵀ *ᵥ flat ξ), Matrix.dotProduct_transpose_mulVec]
    change Complex.exp (((-varianceForm (fun i j => 2*S (quadrature i) (quadrature j)) (transform U ξ)/4:ℝ):ℂ)+
      Complex.I * (meanForm 0 (transform U ξ):ℂ)) = _
    simp only [hv,meanForm,Pi.zero_apply,Finset.sum_const_zero,Complex.ofReal_zero,mul_zero,add_zero]
end
end PurePacking
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open BosonicLearn
open scoped ENNReal Matrix ComplexOrder
open GaussianLearningKL
namespace BalancedSeed
noncomputable section
private def PP (α : Type) [Fintype α] : Prop :=
  ∀ (f : α → ℕ → ℂ) (s : α → ℂ),
      (∀ i, Summable fun k => ‖f i k‖) → (∀ i, HasSum (f i) (s i)) →
      Summable (fun w : α → ℕ => ‖∏ i, f i (w i)‖) ∧
      HasSum (fun w : α → ℕ => ∏ i, f i (w i)) (∏ i, s i)

private lemma PP_equiv (α β : Type) [Fintype α] [Fintype β] (e : α ≃ β) (ih : PP α) : PP β := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (e i)) (fun i => s (e i)) (fun i => hn (e i))
    (fun i => hs (e i))
  let E : (β → ℕ) ≃ (α → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  have hE : ∀ w : β → ℕ, ∏ i, f (e i) (E w i) = ∏ j, f j (w j) := by
    intro w
    exact Equiv.prod_comp e (fun j => f j (w j))
  have hsE : ∏ i, s (e i) = ∏ j, s j := Equiv.prod_comp e s
  refine ⟨?_, ?_⟩
  · have := (Equiv.summable_iff E).mpr h1
    have hfun : ((fun w : α → ℕ => ‖∏ i, f (e i) (w i)‖) ∘ E) =
        fun w : β → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      show ‖∏ i, f (e i) (E w i)‖ = _
      rw [hE]
    rw [hfun] at this
    exact this
  · have := (Equiv.hasSum_iff E).mpr h2
    have hfun : ((fun w : α → ℕ => ∏ i, f (e i) (w i)) ∘ E) =
        fun w : β → ℕ => ∏ j, f j (w j) := by
      funext w
      show ∏ i, f (e i) (E w i) = _
      rw [hE]
    rw [hfun, hsE] at this
    exact this

private lemma PP_empty : PP PEmpty := by
  intro f s _ _
  have h := hasSum_unique (fun w : PEmpty → ℕ => ∏ i, f i (w i))
  have hn := hasSum_unique (fun w : PEmpty → ℕ => ‖∏ i, f i (w i)‖)
  refine ⟨hn.summable, ?_⟩
  convert h using 1
  simp

private lemma PP_option (α : Type) [Fintype α] (ih : PP α) : PP (Option α) := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (some i)) (fun i => s (some i)) (fun i => hn (some i))
    (fun i => hs (some i))
  let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd (β := fun _ => ℕ)
  have hmulN : Summable fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖ :=
    Summable.mul_norm (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hn none) h1
  have hmulS : Summable fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i) :=
    hmulN.of_norm
  have hmul : HasSum (fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i))
      (s none * ∏ i, s (some i)) :=
    HasSum.mul (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hs none) h2 hmulS
  have hEw : ∀ w : Option α → ℕ, E w = (w none, fun i => w (some i)) := fun w => rfl
  refine ⟨?_, ?_⟩
  · have h3 := (Equiv.summable_iff E).mpr hmulN
    have hfun : ((fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖) ∘ E) =
        fun w : Option α → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun] at h3
    exact h3
  · have h3 := (Equiv.hasSum_iff E).mpr hmul
    have hfun : ((fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i)) ∘ E) =
        fun w : Option α → ℕ => ∏ j, f j (w j) := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun, ← Fintype.prod_option s] at h3
    exact h3

private lemma hasSum_pi_prod (I : Type) [Fintype I] : PP I := by
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => PP α) ?_ ?_ ?_ I
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact PP_equiv α β e ih
  · exact PP_empty
  · intro α _ ih
    exact PP_option α ih

private lemma tensorPow_apply {a : Type} (N : ℕ) (M : Matrix a a ℂ) (x y : Fin N → a) :
    WildeQIT.Schumacher.tensorPow N M x y = ∏ i, M (x i) (y i) := rfl

private lemma isDensity_tensorPow_zero {a : Type} (M : Matrix a a ℂ) :
    IsDensity (WildeQIT.Schumacher.tensorPow 0 M) := by
  have hX : ∀ x y : Fin 0 → a, WildeQIT.Schumacher.tensorPow 0 M x y = 1 := by
    intro x y
    rw [tensorPow_apply]
    simp
  refine isDensity_of_posSemidef _ ?_ ?_ ?_
  · intro s z
    have h : ∑ i ∈ s, ∑ j ∈ s, star (z i) * WildeQIT.Schumacher.tensorPow 0 M i j * z j =
        star (∑ i ∈ s, z i) * ∑ i ∈ s, z i := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hX, mul_one]
    rw [h]
    have h2 : star (∑ i ∈ s, z i) * ∑ i ∈ s, z i = ((Complex.normSq (∑ i ∈ s, z i) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h2]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩
  · exact (hasSum_fintype _).summable
  · rw [tsum_fintype]
    simp [hX]

private def productMatrix {n : ℕ} (ρ : Fin n → State (Occupation (Fin 1))) :
    Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ :=
  fun x y => ∏ i, (ρ i).coefficients (fun _ => x i) (fun _ => y i)

private lemma productDensity {n : ℕ} (ρ : Fin n → State (Occupation (Fin 1))) : IsDensity (productMatrix ρ) := by
  induction n with
  | zero => exact isDensity_tensorPow_zero (fun (_ _ : ℕ) => (0:ℂ))
  | succ n ih =>
    let M : Matrix ℕ ℕ ℂ := fun x y => (ρ 0).coefficients (fun _ => x) (fun _ => y)
    have hm : IsDensity M := isDensity_reindex (Equiv.funUnique (Fin 1) ℕ) (ρ 0).density
    have hh := isDensity_reindex (Fin.consEquiv fun _ : Fin (n+1) => ℕ)
      (isDensity_prod hm (ih (fun j => ρ j.succ)))
    have eq : productMatrix ρ = (fun x y : Occupation (Fin (n+1)) =>
       (ρ 0).coefficients (fun _ => x 0) (fun _ => y 0) *
         ∏ i : Fin n, (ρ i.succ).coefficients (fun _ => x i.succ) (fun _ => y i.succ)) := by
      ext x y
      exact Fin.prod_univ_succ _
    rw [eq]
    simpa [productMatrix,Fin.consEquiv,Fin.tail,M] using hh

private def tensorState {n : ℕ} (ρ : Fin n → State (Occupation (Fin 1))) : State (Occupation (Fin n)) :=
  ⟨productMatrix ρ,productDensity ρ⟩

private def axis {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (i : Fin n) : Fin 1 × Fin 2 → ℝ :=
  fun a => ξ (i, a.2)

private theorem tensor_characteristic {n : ℕ} (ρ : Fin n → State (Occupation (Fin 1)))
    (hconv : ∀ i, OscillatorCharacteristicSummable (ρ i).coefficients) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (tensorState ρ).coefficients ξ =
      ∏ i, oscillatorCharacteristic (ρ i).coefficients (axis ξ i) := by
  let e := (Equiv.funUnique (Fin 1) ℕ).symm
  let G (i : Fin n) (u v : Occupation (Fin 1)) :=
    (ρ i).coefficients u v * oscillatorWeylKernel (axis ξ i) v u
  let f (i : Fin n) (u v : ℕ) := G i (e u) (e v)
  have hrow (i : Fin n) (k : ℕ) : Summable (f i k) :=
    e.summable_iff.mpr ((hconv i (axis ξ i)).1 (e k))
  have hcol (i : Fin n) : Summable (fun k : ℕ => ∑' l : ℕ, f i k l) := by
    have h := e.summable_iff.mpr ((hconv i (axis ξ i)).2)
    have he (k : ℕ) : ∑' l, f i k l = ∑' v, G i (e k) v := e.tsum_eq (G i (e k))
    simpa only [he, G, Function.comp_def] using h
  have hchar (i : Fin n) :
      ∑' k : ℕ, ∑' l : ℕ, f i k l = oscillatorCharacteristic (ρ i).coefficients (axis ξ i) := by
    have he (k : ℕ) : ∑' l, f i k l = ∑' v, G i (e k) v := e.tsum_eq (G i (e k))
    simp_rw [he]
    exact e.tsum_eq (fun u => ∑' v, G i u v)
  have hterm (u v : Occupation (Fin n)) :
      (tensorState ρ).coefficients u v * oscillatorWeylKernel ξ v u = ∏ i, f i (u i) (v i) := by
    change (∏ i, (ρ i).coefficients (fun _ => u i) (fun _ => v i)) * (∏ j, _) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [f, G, e, axis, oscillatorWeylKernel]
    left
    congr 1
  have hrowPi (u : Occupation (Fin n)) :
      ∑' v : Occupation (Fin n), ∏ i, f i (u i) (v i) = ∏ i, ∑' l : ℕ, f i (u i) l :=
    (hasSum_pi_prod (Fin n) _ _ (fun i => (hrow i (u i)).norm) (fun i => (hrow i (u i)).hasSum)).2.tsum_eq
  unfold oscillatorCharacteristic
  simp_rw [hterm, hrowPi]
  have h := (hasSum_pi_prod (Fin n) (fun i k => ∑' l, f i k l) _ (fun i => (hcol i).norm)
     (fun i => (hcol i).hasSum)).2.tsum_eq
  exact h.trans (Finset.prod_congr rfl (fun i _ => hchar i))

def diagCov {n : ℕ} (a b : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.diagonal (Sum.elim a b)

private def Γ {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n × Fin 2) : ℝ :=
  2 * diagCov a b (quadrature i) (quadrature j)

private lemma Γ_symmetric {n : ℕ} (a b : Fin n → ℝ) : Matrix.transpose (Γ a b) = Γ a b := by
  have hh : (diagCov a b)ᵀ = diagCov a b := Matrix.diagonal_transpose _
  ext i j
  exact congrArg (2*·) (congrFun (congrFun hh (quadrature i)) (quadrature j))

private lemma variance_Γ {n : ℕ} (a b : Fin n → ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (Γ a b) ξ = ∑ i, (2*a i*ξ (i,0)^2 + 2*b i*ξ (i,1)^2) := by
  simp [varianceForm,Γ,diagCov, Fintype.sum_prod_type, Fin.sum_univ_two, quadrature,
    Matrix.diagonal_apply, mul_ite,ite_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gaussian_product {n : ℕ} (L : Fin n → ℝ) (hL : ∀ i, 1 ≤ L i) :
    ∃ ρ : State (Occupation (Fin n)), IsGaussianState ρ 0
      (diagCov (fun i => L i/2) (fun i => (L i)⁻¹/2)) := by
  let a (i : Fin n) := L i/2
  let b (i : Fin n) := (L i)⁻¹/2
  choose ρ hρ using (fun i => single_mode_squeezed (L i) (hL i))
  refine ⟨tensorState ρ, gaussianAt_of_characteristic _ _ _ (Γ_symmetric a b) ?_⟩
  intro ξ
  change oscillatorCharacteristic _ ξ =
    Complex.exp (((-varianceForm (Γ a b) ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm 0 ξ : ℂ))
  rw [tensor_characteristic ρ (fun i => (hρ i).1.2.2.1)]
  have he (i : Fin n) : oscillatorCharacteristic (ρ i).coefficients (axis ξ i) =
      Complex.exp (((-(2*a i*ξ (i,0)^2 + 2*b i*ξ (i,1)^2)/4 : ℝ) : ℂ)) := by
    have hh := (hρ i).2 (axis ξ i)
    change _ = Complex.exp (((-varianceForm (gamma 1 (a i) (b i)) (axis ξ i)/4 : ℝ) : ℂ) +
      Complex.I * (meanForm 0 (axis ξ i) : ℂ)) at hh
    simpa [variance_base,axis,meanForm] using hh
  simp_rw [he]
  rw [← Complex.exp_sum]
  congr 1
  simp [variance_Γ, meanForm]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end BalancedSeed
end

section
open Matrix
open scoped Matrix InnerProductSpace
namespace BlochMessiah
noncomputable section
abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
abbrev V (n : ℕ) := Idx n → ℝ
abbrev C (n : ℕ) := EuclideanSpace ℂ (Fin n)
def jr {n : ℕ} (x : V n) : V n := Sum.elim (fun j => -x (.inr j)) (fun j => x (.inl j))
def rc {n : ℕ} (x : C n) : V n := Sum.elim (fun i => (x i).re) (fun i => (x i).im)
def cr {n : ℕ} (x : V n) : C n := WithLp.toLp 2 fun i => (x (.inl i):ℂ) + Complex.I*(x (.inr i):ℂ)
def J (n : ℕ) : Matrix (Idx n) (Idx n) ℝ := Matrix.fromBlocks 0 (-1) 1 0
lemma J_apply {n : ℕ} (x : V n) : J n *ᵥ x = jr x := by
  funext i; cases i <;> simp [J,jr,Matrix.fromBlocks_mulVec,Matrix.neg_mulVec]
lemma rc_cr {n : ℕ} (x : V n) : rc (cr x) = x := by funext i; cases i <;> simp [rc,cr]
lemma jr_jr {n : ℕ} (x : V n) : jr (jr x) = -x := by funext i; cases i <;> simp [jr]
lemma dot_jr {n : ℕ} (x y : V n) : jr x ⬝ᵥ jr y = x ⬝ᵥ y := by
  simp [dotProduct,Fintype.sum_sum_type,jr,add_comm]
lemma cross_re {n : ℕ} (x y : C n) :
    (inner ℂ x y).re = rc x ⬝ᵥ rc y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,rc,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simp [Finset.sum_add_distrib,mul_comm]
lemma cross_im {n : ℕ} (x y : C n) :
    (inner ℂ x y).im = jr (rc x) ⬝ᵥ rc y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.im_sum,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,rc,jr,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simp [Finset.sum_add_distrib, Finset.sum_neg_distrib,add_comm,mul_comm]
lemma rd_inner {n : ℕ} (x y : EuclideanSpace ℝ (Idx n)) : inner ℝ x y = (x : V n) ⬝ᵥ (y : V n) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
lemma eigen_orth {n : ℕ} (A : Matrix (Idx n) (Idx n) ℝ) (hs : Aᵀ=A) {x y : V n} {a b : ℝ}
    (hx : A *ᵥ x = a • x) (hy : A *ᵥ y = b • y) (hab : a ≠ b) : x ⬝ᵥ y = 0 := by
  have h : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by rw [dotProduct_comm, ← hs, Matrix.dotProduct_transpose_mulVec,hs,dotProduct_comm]
  rw [hx,hy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp (show (a-b)*(x ⬝ᵥ y)=0 by linear_combination h)).resolve_left (sub_ne_zero.mpr hab)

lemma jr_eigen {n : ℕ} (A : Matrix (Idx n) (Idx n) ℝ) (hA : A*J n*A=J n) (v : V n) {a : ℝ}
    (ha : 0<a) (he : A *ᵥ v=a • v) : A *ᵥ jr v = a⁻¹ • jr v := by
  have h := congrArg (fun B : Matrix (Idx n) (Idx n) ℝ => B *ᵥ v) hA
  change (A*J n*A) *ᵥ v = J n *ᵥ v at h
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,Matrix.mulVec_smul,J_apply] at h
  exact (inv_smul_smul₀ ha.ne' (A *ᵥ jr v)) ▸ (congrArg (fun z : V n => a⁻¹ • z) h)

end
end BlochMessiah
end

section
open Matrix
open scoped Matrix InnerProductSpace
namespace BlochMessiah
noncomputable section
variable {n : ℕ}
abbrev eig {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) := h.1.eigenvalues
abbrev ev {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (i : Idx n) : V n := h.1.eigenvectorBasis i

lemma sym_of_pd {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) : Aᵀ=A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
lemma spec_sum {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (x y : V n) :
    ∑ i, (x ⬝ᵥ ev h i)*(ev h i ⬝ᵥ y) = x ⬝ᵥ y := by
  simpa only [rd_inner] using h.1.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
lemma orth_high {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) {x y : V n} {a : ℝ}
    (ha : 1<a) (hx : A *ᵥ x=a • x)
    (hy : ∀ i, 1<eig h i → ev h i ⬝ᵥ y=0) : x ⬝ᵥ y=0 := by
  rw [← spec_sum h]
  apply Finset.sum_eq_zero; intro i _
  by_cases he : 1<eig h i
  · rw [hy i he,mul_zero]
  · rw [eigen_orth A (sym_of_pd h) hx (h.1.mulVec_eigenvectorBasis i) (by linarith),zero_mul]

lemma middle_eigen {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (hp : A*J n*A=J n) (y : V n)
    (hy : ∀ i, 1<eig h i → ev h i ⬝ᵥ y=0)
    (hj : ∀ i, 1<eig h i → ev h i ⬝ᵥ jr y=0) : A *ᵥ y = y := by
  have eq (i : Idx n) : ev h i ⬝ᵥ (A *ᵥ y) = ev h i ⬝ᵥ y := by
    have e := h.1.mulVec_eigenvectorBasis i
    change A *ᵥ ev h i = eig h i • ev h i at e
    have commute (u : V n) : u ⬝ᵥ (A *ᵥ y) = (A *ᵥ u) ⬝ᵥ y := by
      calc u ⬝ᵥ (A *ᵥ y) = u ⬝ᵥ (Aᵀ *ᵥ y) := by rw [sym_of_pd h]
           _ = y ⬝ᵥ (A *ᵥ u) := Matrix.dotProduct_transpose_mulVec ..
           _ = _ := dotProduct_comm ..
    rw [commute, e,smul_dotProduct,smul_eq_mul]
    rcases lt_trichotomy (eig h i) 1 with hh|hh|hh
    · have hx := jr_eigen A hp (ev h i) (h.eigenvalues_pos i) e
      have ho := orth_high h ((one_lt_inv₀ (h.eigenvalues_pos i)).mpr hh) hx hj
      rw [dot_jr] at ho
      rw [ho,mul_zero]
    · rw [hh,one_mul]
    · rw [hy i hh,mul_zero]
  funext k
  have he := congrArg (fun z : ℝ => z) (spec_sum h (Pi.single k 1) (A *ᵥ y))
  simp_rw [eq] at he
  rw [spec_sum] at he
  simpa using he.symm

lemma upper_orthonormal {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (hp : A*J n*A=J n) :
    Orthonormal ℂ (fun i : {i // 1<eig h i} => cr (ev h i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  apply Complex.ext
  · rw [cross_re,rc_cr,rc_cr]
    have hh := orthonormal_iff_ite.mp h.1.eigenvectorBasis.orthonormal i.val j.val
    rw [rd_inner] at hh
    change ev h i ⬝ᵥ ev h j = _ at hh
    rw [hh]
    split_ifs <;> simp_all [Subtype.ext_iff]
  · rw [cross_im,rc_cr,rc_cr]
    have hlow := jr_eigen A hp (ev h i) (h.eigenvalues_pos i) (h.1.mulVec_eigenvectorBasis i)
    have lt := (inv_lt_one₀ (h.eigenvalues_pos i)).mpr i.property
    rw [eigen_orth A (sym_of_pd h) hlow (h.1.mulVec_eigenvectorBasis j) (ne_of_lt (lt.trans j.property))]
    split_ifs <;> simp
end
end BlochMessiah
end

section
open Matrix
open scoped Matrix InnerProductSpace
namespace BlochMessiah
noncomputable section
variable {n : ℕ}

private lemma extend_high {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (hp : A*J n*A=J n) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (C n), ∀ i, 1<eig h i → ∃ k, b k=cr (ev h i) := by
  classical
  let f (i : {i // 1<eig h i}) := cr (ev h i)
  have hf : Orthonormal ℂ f := upper_orthonormal h hp
  obtain ⟨Y,b,hY,hb⟩ := hf.toSubtypeRange.exists_orthonormalBasis_extension
  have hcard : Fintype.card (Fin n) = Fintype.card (↥Y) :=
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n)).symm.trans (Module.finrank_eq_card_basis b.toBasis)
  let e : (↥Y) ≃ Fin n := Fintype.equivOfCardEq hcard.symm
  refine ⟨b.reindex e,fun i hi => ?_⟩
  let y : ↥Y := ⟨f ⟨i,hi⟩,hY ⟨⟨i,hi⟩,rfl⟩⟩
  exact ⟨e y, by simp [OrthonormalBasis.reindex_apply,hb,y,f]⟩

theorem upper_basis {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (hp : A*J n*A=J n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (C n)) (L : Fin n → ℝ),
      (∀ i, 1≤L i) ∧ ∀ i, A *ᵥ rc (b i) = L i • rc (b i) := by
  classical
  obtain ⟨b,hb⟩ := extend_high h hp
  suffices chooseL : ∀ k, ∃ t : ℝ, 1≤t ∧ A *ᵥ rc (b k) = t • rc (b k) by
    choose L hL he using chooseL
    exact ⟨b,L,hL,he⟩
  intro k
  by_cases hhit : ∃ i, 1<eig h i ∧ b k=cr (ev h i)
  · obtain ⟨i,hi,he⟩ := hhit
    exact ⟨eig h i,hi.le,by rw [he,rc_cr]; exact h.1.mulVec_eigenvectorBasis i⟩
  · refine ⟨1,le_rfl,?_⟩
    rw [one_smul]
    have hall (i : Idx n) (hi : 1<eig h i) : inner ℂ (cr (ev h i)) (b k) = 0 := by
      obtain ⟨l,hl⟩ := hb i hi
      have hne : l≠k := by intro hk; exact hhit ⟨i,hi,hk ▸ hl⟩
      rw [← hl,orthonormal_iff_ite.mp b.orthonormal,if_neg hne]
    apply middle_eigen h hp
    · intro i hi
      simpa only [cross_re,rc_cr,Complex.zero_re] using congrArg Complex.re (hall i hi)
    · intro i hi
      have hdot : jr (ev h i) ⬝ᵥ rc (b k) = 0 := by
        simpa only [cross_im,rc_cr,Complex.zero_im] using congrArg Complex.im (hall i hi)
      have ht := dot_jr (jr (ev h i)) (rc (b k))
      simpa only [jr_jr,neg_dotProduct,hdot,neg_eq_zero] using ht
end
end BlochMessiah
end

section
open Matrix
open scoped Matrix InnerProductSpace
namespace BlochMessiah
noncomputable section
variable {n : ℕ}
def unitary (b : OrthonormalBasis (Fin n) ℂ (C n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j => b j i)
lemma unitary_ok (b : OrthonormalBasis (Fin n) ℂ (C n)) : (unitary b)ᴴ*unitary b=1 := by
  ext i j
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,unitary,Matrix.of_apply,dotProduct,
    Pi.star_apply,Matrix.one_apply] using h

def cols (b : OrthonormalBasis (Fin n) ℂ (C n)) (j : Idx n) : V n :=
  Sum.elim (fun i => rc (b i)) (fun i => jr (rc (b i))) j
lemma cols_orth (b : OrthonormalBasis (Fin n) ℂ (C n)) (i j : Idx n) :
    cols b i ⬝ᵥ cols b j = if i=j then 1 else 0 := by
  have h (k l : Fin n) : inner ℂ (b k) (b l) = if k=l then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal k l
  have hRe (k l : Fin n) : rc (b k) ⬝ᵥ rc (b l) = if k=l then 1 else 0 := by
    rw [← cross_re,h]; split_ifs <;> rfl
  have hIm (k l : Fin n) : jr (rc (b k)) ⬝ᵥ rc (b l) = 0 := by
    rw [← cross_im,h]; split_ifs <;> rfl
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [cols] using hRe i j
    | inr j => simpa [cols,dotProduct_comm (rc (b i))] using hIm j i
  | inr i =>
    cases j with
    | inl j => simpa [cols] using hIm i j
    | inr j => simpa [cols,dot_jr] using hRe i j
lemma real_entry (b : OrthonormalBasis (Fin n) ℂ (C n)) (i j : Idx n) :
    PurePacking.realify (unitary b) i j = cols b j i := by cases i <;> cases j <;> rfl
lemma real_orth (b : OrthonormalBasis (Fin n) ℂ (C n)) :
    PurePacking.realify (unitary b) * (PurePacking.realify (unitary b))ᵀ = 1 := by
  rw [Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)]
  ext i j
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,real_entry,Matrix.one_apply,dotProduct] using cols_orth b i j

lemma eigen_factor (A : Matrix (Idx n) (Idx n) ℝ) (hp : A*J n*A=J n)
    (b : OrthonormalBasis (Fin n) ℂ (C n)) (L : Fin n → ℝ) (hL : ∀ i, 1≤L i)
    (he : ∀ i, A *ᵥ rc (b i)=L i • rc (b i)) :
    PurePacking.realify (unitary b) * Matrix.diagonal (Sum.elim L (fun i => (L i)⁻¹)) *
      (PurePacking.realify (unitary b))ᵀ = A := by
  let R := PurePacking.realify (unitary b)
  let d := Sum.elim L (fun i => (L i)⁻¹)
  have eig (j : Idx n) : A *ᵥ cols b j = d j • cols b j := by
    cases j with
    | inl j => exact he j
    | inr j => exact jr_eigen A hp _ (lt_of_lt_of_le zero_lt_one (hL j)) (he j)
  have eq : A*R=R*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    simpa only [R,Matrix.mul_apply,real_entry,Matrix.mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul,mul_comm (d j)] using congrFun (eig j) i
  change R*(Matrix.diagonal d)*Rᵀ = A
  rw [← eq,Matrix.mul_assoc,show R*Rᵀ=1 from real_orth b,Matrix.mul_one]
end
end BlochMessiah
end

section
open BosonicLearn BosonicResources BlochMessiah GaussianLearningKL
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix
noncomputable section
theorem _root_.BosonicResources.pure_covariance_realization {n : ℕ} (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hW : W.PosDef)
    (hpure : let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
      W*Ω*W = (1/4:ℝ) • Ω) :
    ∃ ρ : State (Occupation (Fin n)), IsGaussianState ρ 0 W ∧ IsPure ρ := by
  let Ω := Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1 : Matrix (Fin n) (Fin n) ℝ) 0
  let A := (2:ℝ) • W
  have hA : A.PosDef := hW.smul (by norm_num)
  have hJ : J n = -Ω := by ext i j; cases i <;> cases j <;> simp [J,Ω]
  have h := hpure
  change W*Ω*W = (1/4:ℝ) • Ω at h
  have hsym : A * J n * A = J n := by norm_num [A,hJ,smul_smul,h]
  obtain ⟨b,L,hL,he⟩ := upper_basis hA hsym
  let D := BalancedSeed.diagCov (fun i => L i/2) (fun i => (L i)⁻¹/2)
  have heq : PurePacking.realify (unitary b) * D * (PurePacking.realify (unitary b))ᵀ = W := by
    have hh := eigen_factor A hsym b L hL he
    have hd : D = (1/2:ℝ) • Matrix.diagonal (Sum.elim L (fun i => (L i)⁻¹)) := by
      ext i j
      by_cases e : i=j
      · subst j; cases i <;> simp [D,BalancedSeed.diagCov, Matrix.smul_apply,div_eq_inv_mul]
      · simp [D,BalancedSeed.diagCov,e]
    rw [hd,Matrix.mul_smul,Matrix.smul_mul,hh]
    simp [A,smul_smul]
  obtain ⟨τ,hg⟩ := BalancedSeed.gaussian_product L hL
  have hdet : D.det=(1/4:ℝ)^n := by
    rw [show D=Matrix.diagonal (Sum.elim (fun i => L i/2) (fun i => (L i)⁻¹/2)) from rfl,
      Matrix.det_diagonal, Fintype.prod_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,← Finset.prod_mul_distrib]
    have hprod (i : Fin n) : L i/2 * ((L i)⁻¹/2) = 1/4 := by
      have h0 := lt_of_lt_of_le zero_lt_one (hL i)
      field_simp; ring
    simp [hprod]
  obtain ⟨ψ,hψ,hτ⟩ := (pure_iff_det τ 0 D hg).mpr hdet
  have hrot := PurePacking.rotate_gaussian τ ψ hψ hτ D hg (unitary b) (unitary_ok b)
  dsimp only at hrot
  rw [heq] at hrot
  exact ⟨_,hrot,⟨_,(by rw [LinearIsometry.norm_map]; exact hψ),rfl⟩⟩
end
end
end CalibrationPureCovarianceRealization

section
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
end

section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal Matrix MatrixOrder BigOperators
namespace RelativeGaussian
/-- Simultaneous diagonalization of two positive definite real quadratic forms by congruence. -/
lemma sim_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (T : Matrix ι ι ℝ) (eig : ι → ℝ), IsUnit T ∧ (∀ i, 0 < eig i) ∧
      A = T * diagonal eig * Tᴴ ∧ B = T * Tᴴ := by
  let W := CFC.sqrt B
  have hW : W.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt B hB.isStrictlyPositive)
  have hW2 : W * W = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let H := W⁻¹ * A * W⁻¹
  have hH : H.PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B := W⁻¹)
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit))
    simpa only [hW.inv.isHermitian.eq] using h
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hs : H = U * diagonal hH.isHermitian.eigenvalues * Uᴴ := by
    have spec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using spec
  refine ⟨W * U, hH.isHermitian.eigenvalues, hW.isUnit.mul hU, hH.eigenvalues_pos, ?_, ?_⟩
  · calc A = W * H * W := by
           dsimp [H]
           rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hWd, Matrix.one_mul,
             Matrix.nonsing_inv_mul_cancel_right _ _ hWd]
         _ = _ := by
           conv_lhs => rw [hs]
           rw [Matrix.conjTranspose_mul, hW.isHermitian.eq]
           simp only [Matrix.mul_assoc]
  · rw [← hW2, Matrix.conjTranspose_mul, hW.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul]


end RelativeGaussian
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder ENNReal Matrix.Norms.L2Operator

namespace Calibrated

abbrev Obs (d : Type) := EuclideanSpace ℝ d
abbrev Mat (d : Type) := Matrix d d ℝ

instance matMeasurable {d : Type} : MeasurableSpace (Mat d) :=
  inferInstanceAs (MeasurableSpace (d → d → ℝ))

instance matBorel {d : Type} [Fintype d] : BorelSpace (Mat d) :=
  inferInstanceAs (BorelSpace (d → d → ℝ))

lemma closed_psd {d : Type} [Fintype d] :
    IsClosed {a : Mat d | a.PosSemidef} := by
  have hset : {a : Mat d | a.PosSemidef} =
      {a : Mat d | aᴴ = a} ∩ ⋂ x : d → ℝ, {a : Mat d | 0 ≤ star x ⬝ᵥ (a *ᵥ x)} := by
    ext a
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [hset]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x => ?_)
  apply isClosed_le continuous_const
  unfold dotProduct Matrix.mulVec
  fun_prop


end Calibrated
end

section
open Matrix Finset MeasureTheory ProbabilityTheory RelativeGaussian
open scoped Matrix MatrixOrder BigOperators ENNReal

namespace Calibrated
abbrev D (n : ℕ) := Fin n ⊕ Fin n
abbrev Batch (d : Type) (M : ℕ) := Fin M → Obs d

noncomputable def empiricalMean {d : Type} (M : ℕ) (y : Batch d M) : d → ℝ :=
  fun i => (1/(M:ℝ)) * ∑ j, WithLp.ofLp (y j) i

noncomputable def empiricalCov {d : Type} (M : ℕ) (y : Batch d M) : Mat d :=
  Matrix.of fun i j => (1/(M:ℝ)) * ∑ k, (WithLp.ofLp (y k) i - empiricalMean M y i) *
    (WithLp.ofLp (y k) j - empiricalMean M y j)

lemma measurable_empiricalMean {d : Type} [Fintype d] (M : ℕ) :
    Measurable (empiricalMean (d := d) M) := by
  apply measurable_pi_lambda
  intro i
  unfold empiricalMean
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  exact (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply j))

lemma measurable_empiricalCov {d : Type} [Fintype d] (M : ℕ) :
    Measurable (empiricalCov (d := d) M) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  unfold empiricalCov
  change Measurable (fun y : Batch d M => (1/(M:ℝ)) * ∑ k, (WithLp.ofLp (y k) i - empiricalMean M y i) *
    (WithLp.ofLp (y k) j - empiricalMean M y j))
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro k _
  have m (r : d) := (measurable_pi_apply r).comp ((WithLp.measurable_ofLp 2 (d → ℝ)).comp
    (measurable_pi_apply (X := fun _ : Fin M => Obs d) k))
  have m' (r : d) := (measurable_pi_apply r).comp (measurable_empiricalMean (d := d) M)
  exact ((m i).sub (m' i)).mul ((m j).sub (m' j))


end Calibrated
end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped ENNReal

namespace Calibrated

abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def takeHist {O : Type} {L t : ℕ} (h : L ≤ t) (x : Hist O t) : Hist O L :=
  fun i => x (Fin.castLE h i)

def lastHist {O : Type} (L M : ℕ) (x : Hist O (L+M)) : Hist O M :=
  fun i => x (Fin.natAdd L i)

lemma measurable_take {O : Type} [MeasurableSpace O] {L t : ℕ} (h : L ≤ t) :
    Measurable (takeHist (O := O) h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_last {O : Type} [MeasurableSpace O] (L M : ℕ) :
    Measurable (lastHist (O := O) L M) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def snocHist {O : Type} {t : ℕ} (p : Hist O t × O) : Hist O (t+1) :=
  Fin.snoc (α := fun _ => O) p.1 p.2

lemma measurable_snoc {O : Type} [MeasurableSpace O] (t : ℕ) : Measurable (snocHist (O := O) (t := t)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocHist] using (measurable_snd : Measurable (Prod.snd : Hist O t × O → O))
  · simp only [snocHist,Fin.snoc_castSucc]
    exact ((measurable_pi_apply (X := fun _ : Fin t => O) j).comp measurable_fst)

private lemma take_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    takeHist (Nat.le_add_right L (k+1)) (snocHist (b,o)) = takeHist (Nat.le_add_right L k) b := by
  funext i
  change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.castLE (Nat.le_add_right L k) i)) = _
  exact Fin.snoc_castSucc (α := fun _ => O) o _ _

private lemma last_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    lastHist L (k+1) (snocHist (b,o)) = snocHist (lastHist L k b, o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => O) b o (Fin.last (L+k)) = Fin.snoc (α := fun _ => O) _ _ (Fin.last k)
    simp
  · change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.natAdd L j)) = Fin.snoc (α := fun _ => O) _ _ (Fin.castSucc j)
    simp only [Fin.snoc_castSucc]
    rfl

lemma seq_probability {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw κ t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hκ ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (measurable_snoc t).aemeasurable

private lemma snoc_pi {O : Type} [MeasurableSpace O] (P : Measure O) [IsProbabilityMeasure P]
    (k : ℕ) (f : Hist O (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, ∫⁻ o, f (snocHist (b,o)) ∂P ∂Measure.pi (fun _ : Fin k => P)) =
    ∫⁻ x, f x ∂Measure.pi (fun _ : Fin (k+1) => P) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => O) (Fin.last k)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) (Fin.last k)).symm
  have hm : ((P.prod (Measure.pi (fun _ : Fin k => P))).map e.symm) = _ := h.map_eq
  rw [← hm,lintegral_map hf e.symm.measurable]
  calc
    _ = ∫⁻ p, f (snocHist (p.2,p.1)) ∂(P.prod (Measure.pi fun _ : Fin k => P)) :=
      (lintegral_prod_symm' _ ((hf.comp (measurable_snoc k)).comp measurable_swap)).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      simp [e,snocHist,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- The law of a repeated final measurement is an iid statistical experiment conditional on its prefix. -/
theorem integral_repeated {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (L : ℕ) (hL : L ≤ N) (K : Kernel (Hist O L) O) [IsMarkovKernel K]
    (hpost : ∀ (t : Fin N) (h : L ≤ t) (x : Hist O t), κ t x = K (takeHist h x))
    (k : ℕ) (hk : L+k ≤ N) (f : Hist O L × Hist O k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) hk) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin k => K h)) ∂sequentialLaw κ L hL := by
  induction k with
  | zero =>
    apply lintegral_congr
    intro h
    rw [Measure.pi_of_empty (fun _ : Fin 0 => K h) (lastHist L 0 h), lintegral_dirac']
    · rfl
    · exact hf.comp measurable_prodMk_left
  | succ k ih =>
    let g (p : Hist O L × Hist O k) := ∫⁻ o, f (p.1,snocHist (p.2,o)) ∂K p.1
    have hinner : Measurable (fun p : (Hist O L × Hist O k) × O => f (p.1.1, snocHist (p.1.2,p.2))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snoc k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hg : Measurable g := hinner.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
    have := seq_probability κ hκ (L+k) (by omega)
    have := hκ ⟨L+k,hk⟩
    have hb : Measurable (fun x : Hist O (L+(k+1)) => f (takeHist (Nat.le_add_right L (k+1)) x,lastHist L (k+1) x)) :=
      hf.comp ((measurable_take _).prodMk (measurable_last _ _))
    change (∫⁻ x, f _ ∂((sequentialLaw κ (L+k) _ ⊗ₘ κ ⟨L+k,hk⟩).map snocHist)) = _
    refine (lintegral_map hb (measurable_snoc (L+k))).trans ?_
    refine (Measure.lintegral_compProd (hb.comp (measurable_snoc (L+k)))).trans ?_
    simp only [Function.comp_apply, hpost ⟨L+k,hk⟩ (Nat.le_add_right L k)]
    refine Eq.trans (b := ∫⁻ x, g (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) (by omega)) ?_ ?_
    · apply lintegral_congr
      intro x
      apply lintegral_congr
      intro o
      rw [take_snoc L k x o,last_snoc L k x o]
    rw [ih (by omega) g hg]
    apply lintegral_congr
    intro h
    exact snoc_pi (K h) k (fun y => f (h,y)) (hf.comp measurable_prodMk_left)
end Calibrated
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace Calibrated

/-- Retain the prefix of a scheme and repeat its last measurement using that prefix. -/
noncomputable def repeatReadout {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) : AdaptiveScheme n (L+M) O where
  povm t x := if h : (t:ℕ) < L then R.povm ⟨t,Nat.lt_succ_of_lt h⟩ x
    else R.povm (Fin.last L) (takeHist (le_of_not_gt h) x)
  round ρ t := if h : (t:ℕ) < L then R.round ρ ⟨t,Nat.lt_succ_of_lt h⟩
    else (R.round ρ (Fin.last L)).comap (takeHist (le_of_not_gt h)) (measurable_take _)
  round_markov ρ t := by
    split
    · exact R.round_markov ρ _
    · have := R.round_markov ρ (Fin.last L)
      infer_instance
  round_born ρ hρ t x := by
    split
    · exact R.round_born ρ hρ _ _
    · simp only [Kernel.comap_apply]
      exact R.round_born ρ hρ _ _

lemma gaussian_repeat {n L M : ℕ}
    (R : AdaptiveScheme n (L+1) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (hR : IsGaussianScheme R) : IsGaussianScheme (repeatReadout R M) := by
  intro t x
  dsimp [repeatReadout]
  split
  · exact hR _ _
  · exact hR _ _

private lemma prefix_eq {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (t : ℕ) (ht : t ≤ L) :
    sequentialLaw ((repeatReadout R M).round ρ) t (ht.trans (Nat.le_add_right L M)) =
    sequentialLaw (R.round ρ) t (ht.trans (Nat.le_succ L)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [sequentialLaw]
    rw [ih (Nat.le_of_succ_le ht)]
    simp only [repeatReadout, dif_pos (show t<L by omega)]

theorem repeated_integral {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (f : Hist O L × Hist O M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L M) x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ (Fin.last L) h))
      ∂sequentialLaw (R.round ρ) L (Nat.le_succ L) := by
  have := R.round_markov ρ (Fin.last L)
  rw [← prefix_eq R M ρ L le_rfl]
  apply integral_repeated ((repeatReadout R M).round ρ) ((repeatReadout R M).round_markov ρ)
    L (Nat.le_add_right L M) (R.round ρ (Fin.last L)) _ M le_rfl f hf
  intro t ht x
  simp only [repeatReadout,dif_neg (not_lt.mpr ht),Kernel.comap_apply]

end Calibrated
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix

namespace Calibrated
abbrev Space (n : ℕ) := Obs (D n)
abbrev FMat (n : ℕ) := Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ
abbrev Device (n : ℕ) := FockPOVM (Occupation (Fin n)) (Space n)

structure Readouts (n : ℕ) where
  P : Mat (D n) → Device n
  W : Mat (D n) → Mat (D n)
  mW : Measurable W
  physical : ∀ h, IsGaussianMeasurement (P h) (W h)
  K : FMat n → Kernel (Mat (D n)) (Space n)
  markov : ∀ ρ, IsMarkovKernel (K ρ)
  born : ∀ ρ, IsDensity ρ → ∀ h, (K ρ) h = (P h).law ρ

structure Stage (n L : ℕ) where
  R : AdaptiveScheme n (L+1) (Space n)
  w : Hist (Space n) L → Mat (D n)
  meas : Measurable w
  gauss : IsGaussianScheme R
  last : ∀ h, IsGaussianMeasurement (R.povm (Fin.last L) h) (w h)

noncomputable def zeroStage {n : ℕ} (F : Readouts n) (H : Mat (D n)) : Stage n 0 where
  R := {
    povm := fun _ _ => F.P H
    round := fun ρ t => Kernel.const _ (F.K ρ H)
    round_markov := fun ρ _ => by have := F.markov ρ; infer_instance
    round_born := fun ρ hd _ _ => F.born _ hd H }
  w := fun _ => F.W H
  meas := measurable_const
  gauss := fun _ _ => ⟨_,F.physical _⟩
  last := fun _ => F.physical _

/-- Append the selected measurement of a measurable family to an arbitrary protocol. -/
noncomputable def appendReadout {n B : ℕ} (R : AdaptiveScheme n B (Space n))
    (F : Readouts n) (I : Hist (Space n) B → Mat (D n)) (mI : Measurable I) :
    AdaptiveScheme n (B+1) (Space n) where
  povm t x := if h : (t:ℕ) < B then R.povm ⟨t,h⟩ x else F.P (I (takeHist (le_of_not_gt h) x))
  round ρ t := if h : (t:ℕ)<B then R.round ρ ⟨t,h⟩
    else (F.K ρ).comap (I ∘ takeHist (le_of_not_gt h)) (mI.comp (measurable_take _))
  round_markov ρ t := by
    split
    · exact R.round_markov _ _
    · have := F.markov ρ; infer_instance
  round_born ρ hd t x := by
    split
    · exact R.round_born _ hd _ _
    · exact F.born _ hd _

lemma gaussian_append {n B : ℕ} (R : AdaptiveScheme n B (Space n)) (hR : IsGaussianScheme R)
    (F : Readouts n) (I : Hist (Space n) B → Mat (D n)) (mI : Measurable I) :
    IsGaussianScheme (appendReadout R F I mI) := by
  intro t x
  dsimp [appendReadout]
  split
  · exact hR _ _
  · exact ⟨_,F.physical _⟩

lemma law_append {n B : ℕ} (R : AdaptiveScheme n B (Space n))
    (F : Readouts n) (I : Hist (Space n) B → Mat (D n)) (mI : Measurable I) (ρ : FMat n)
    (t : ℕ) (ht : t ≤ B) :
    sequentialLaw ((appendReadout R F I mI).round ρ) t (ht.trans (Nat.le_succ B)) =
    sequentialLaw (R.round ρ) t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [sequentialLaw]
    rw [ih (Nat.le_of_succ_le ht)]
    simp only [appendReadout, dif_pos (show t<B by omega)]

noncomputable def proxy {n L : ℕ} (s : Stage n L) (B : ℕ)
    (p : Hist (Space n) L × Hist (Space n) B) : Mat (D n) :=
  (8/7:ℝ) • empiricalCov B p.2 - s.w p.1

lemma measurable_proxy {n L : ℕ} (s : Stage n L) (B : ℕ) :
    Measurable (proxy s B) := by
  apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
  exact ((((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    ((measurable_empiricalCov B).comp measurable_snd)))).const_mul (8/7:ℝ)).sub
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (s.meas.comp measurable_fst)))

def cut {O : Type} (L B : ℕ) (x : Hist O (L+B)) := (takeHist (Nat.le_add_right L B) x,lastHist L B x)

lemma measurable_cut {O : Type} [MeasurableSpace O] (L B : ℕ) : Measurable (cut (O := O) L B) :=
  (measurable_take _).prodMk (measurable_last _ _)

noncomputable def step {n L : ℕ} (s : Stage n L) (F : Readouts n) (B : ℕ) : Stage n (L+B) :=
  let I := proxy s B ∘ cut L B
  let mI := (measurable_proxy s B).comp (measurable_cut L B)
  { R := appendReadout (repeatReadout s.R B) F I mI
    w := F.W ∘ I
    meas := F.mW.comp mI
    gauss := gaussian_append _ (gaussian_repeat _ s.gauss) F _ _
    last := fun h => by
      change IsGaussianMeasurement (if h' : (Fin.last (L+B):ℕ)< L+B then _ else _) _
      rw [dif_neg (by simp)]
      exact F.physical _ }

end Calibrated
end

section
open Matrix Set MeasureTheory TopologicalSpace
open scoped Matrix MatrixOrder ENNReal
namespace Calibrated

/-- Positive definiteness is open along continuous symmetric families. -/
lemma open_pd_family {X d : Type} [TopologicalSpace X] [Fintype d]
    (f : X → Mat d) (hf : Continuous f) (hherm : ∀ x, (f x).IsHermitian) :
    IsOpen {x | (f x).PosDef} := by
  let U := Metric.sphere (0 : d → ℝ) 1
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : d → ℝ) 1)
  let q (p : X × U) : ℝ := (p.2.val) ⬝ᵥ ((f p.1) *ᵥ p.2.val)
  have hq : Continuous q := by
    have u (i : d) : Continuous (fun p : X × U => p.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have v (i j : d) : Continuous (fun p : X × U => f p.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (hf.comp continuous_fst))
    exact continuous_finsetSum _ (fun i _ => (u i).mul (continuous_finsetSum _ (fun j _ => (v i j).mul (u j))))
  have closedBad := isClosedMap_fst_of_compactSpace (X := X) (Y := U) {p | q p ≤ 0}
    (isClosed_le hq continuous_const)
  have eq : {x | (f x).PosDef} = (Prod.fst '' {p : X × U | q p ≤ 0})ᶜ := by
    ext x
    have h (y : U) : ‖y.val‖=1 := by simpa [U] using y.prop
    constructor
    · intro hp hbad
      obtain ⟨⟨z,y⟩,hbad,rfl⟩ := hbad
      have hne : y.val ≠ 0 := by intro hzero; simpa [hzero] using h y
      have hpos := hp.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      exact (not_le_of_gt hpos) hbad
    · intro hn
      apply Matrix.PosDef.of_dotProduct_mulVec_pos (hherm x)
      intro u hu
      have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let y : U := ⟨‖u‖⁻¹ • u, by
        simp [U,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hu'),hu'.ne']⟩
      have hy : 0 < q (x,y) := lt_of_not_ge fun hneg => hn ⟨(x,y),hneg,rfl⟩
      change 0 < (‖u‖⁻¹ • u) ⬝ᵥ ((f x) *ᵥ (‖u‖⁻¹ • u)) at hy
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hy
      change 0 < ‖u‖⁻¹ * (‖u‖⁻¹ * (u ⬝ᵥ (f x) *ᵥ u)) at hy
      simpa using pos_of_mul_pos_right (pos_of_mul_pos_right hy (inv_nonneg.mpr hu'.le)) (inv_nonneg.mpr hu'.le)
  rw [eq]
  exact closedBad.isOpen_compl

/-- A fixed countable grid rounds every positive covariance upward by a factor 20/19. -/
lemma grid {d : Type} [Fintype d] [DecidableEq d] :
    ∃ H : ℕ → Mat d, ∃ index : Mat d → ℕ, Measurable index ∧
      ∀ D : Mat d, D.PosDef → ((H (index D))-D).PosSemidef ∧
        ((20/19:ℝ) • D-H (index D)).PosSemidef ∧ (H (index D)).PosDef := by
  classical
  have : SeparableSpace (Mat d) := inferInstanceAs (SeparableSpace (d → d → ℝ))
  let sym (x : Mat d) := (1/2:ℝ) • (x+xᴴ)
  have hs : Continuous sym := by dsimp [sym]; fun_prop
  have hh (x : Mat d) : (sym x).IsHermitian := by
    change ((1/2:ℝ) • (x+xᴴ))ᴴ = _
    simp [sym,add_comm]
  let H (i : ℕ) := sym (denseSeq (Mat d) i)
  let good (D : Mat d) (i : ℕ) := (H i-D).PosSemidef ∧ ((20/19:ℝ) • D-H i).PosSemidef ∧ (H i).PosDef
  have existsGood (D : Mat d) (hD : D.PosDef) : ∃ i, good D i := by
    let A : Set (Mat d) := {x | (sym x-D).PosDef ∧ ((20/19:ℝ) • D-sym x).PosDef}
    have hopen : IsOpen A :=
      (open_pd_family _ (hs.sub continuous_const) (fun x => (hh x).sub hD.isHermitian)).inter
        (open_pd_family _ (continuous_const.sub hs) (fun x => (hD.isHermitian.smul (IsSelfAdjoint.all _)).sub (hh x)))
    let m := (39/38:ℝ) • D
    have hsym : sym m = m := by
      have hm : m.IsHermitian := hD.isHermitian.smul (IsSelfAdjoint.all _)
      unfold sym
      rw [hm.eq]
      module
    have hm : m ∈ A := by
      change (sym m-D).PosDef ∧ ((20/19:ℝ) • D-sym m).PosDef
      rw [hsym]
      constructor <;> convert hD.smul (show 0 < (1/38:ℝ) by norm_num) using 1 <;> dsimp [m] <;> module
    obtain ⟨x,hx, i, rfl⟩ := (denseRange_denseSeq (Mat d)).inter_open_nonempty A hopen ⟨m,hm⟩
    refine ⟨i,hx.1.posSemidef,hx.2.posSemidef,?_⟩
    have := hD.add_posSemidef hx.1.posSemidef
    simpa [H,add_sub_cancel] using this
  have mgood (i : ℕ) : MeasurableSet {D : Mat d | good D i} := by
    have m1 : Continuous (fun D : Mat d => H i-D) := by fun_prop
    have m2 : Continuous (fun D : Mat d => (20/19:ℝ) • D-H i) := by fun_prop
    exact (m1.measurable closed_psd.measurableSet).inter
      ((m2.measurable closed_psd.measurableSet).inter (MeasurableSet.const _))
  let ok (D : Mat d) (i : ℕ) := good D i ∨ ¬∃ j, good D j
  have hex (D : Mat d) : ∃ i, ok D i := by by_cases h : ∃i,good D i; exact h.imp (fun _ => Or.inl); exact ⟨0,Or.inr h⟩
  have mok (i : ℕ) : MeasurableSet {D : Mat d | ok D i} := by
    suffices {D : Mat d | ok D i} = {D | good D i} ∪ (⋃ j, {D | good D j})ᶜ by
      rw [this]
      exact (mgood i).union (MeasurableSet.iUnion mgood).compl
    ext D; simp [ok]
  exact ⟨H,fun D => Nat.find (hex D),measurable_find hex mok,
    fun D hD => (Nat.find_spec (hex D)).resolve_right (not_not.mpr (existsGood D hD))⟩
end Calibrated
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix ENNReal

namespace Calibrated
noncomputable section

lemma measurable_pd {d : Type} [Fintype d] [DecidableEq d] : MeasurableSet {M : Mat d | M.PosDef} := by
  have he : {M : Mat d | M.PosDef} = {M | M.PosSemidef} ∩ {M | M.det ≠ 0} := by
    ext M; exact ⟨fun h => ⟨h.posSemidef,h.det_pos.ne'⟩,
      fun ⟨hp,hu⟩ => hp.posDef_iff_det_ne_zero.mpr hu⟩
  rw [he]
  exact closed_psd.measurableSet.inter ((isClosed_eq (by fun_prop : Continuous (Matrix.det : Mat d → ℝ)) continuous_const).measurableSet.compl)

lemma vacuum_device (n : ℕ) : ∃ P : Device n, IsGaussianMeasurement P ((1/2:ℝ) • (1 : Mat (D n))) := by
  obtain ⟨ρ,_,hρ⟩ := vacuum_isGaussianState n
  apply GaussianSeedPOVM.exists_of_pure ρ _ hρ
  apply (pure_iff_det _ _ _ hρ).mpr
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum,Fintype.card_fin,pow_add,← mul_pow]
  norm_num

/-- Turn a pointwise physical readout into a measurable adaptive readout. The
countable table incurs a factor 20/19 in rounding its input covariance upward.
All nonpositive inputs use the fixed heterodyne device. -/
theorem readout_table (n : ℕ) (hn : 1≤n)
    (balance : ∀ H : Mat (D n), H.PosDef → ∃ (W : Mat (D n)) (P : Device n),
      IsGaussianMeasurement P W ∧
      ∀ (ρ : State (Occupation (Fin n))) (μ : D n → ℝ) (S : Mat (D n)), IsGaussianState ρ μ S →
        ∀ a : ℝ, 1≤a → (H-S).PosSemidef → (a • S-H).PosSemidef →
          (Real.sqrt a • S-W).PosSemidef) :
    ∃ F : Readouts n, F.W 0 = (1/2:ℝ) • (1 : Mat (D n)) ∧
      ∀ (ρ : State (Occupation (Fin n))) (μ : D n → ℝ) (S : Mat (D n)), IsGaussianState ρ μ S →
        ∀ (X : Mat (D n)) (a : ℝ), 2≤a → (X-S).PosSemidef → ((19/20*a) • S-X).PosSemidef →
          (Real.sqrt a • S-F.W X).PosSemidef := by
  classical
  obtain ⟨H,index,mindex,hgrid⟩ := grid (d:=D n)
  obtain ⟨P₀,hP₀⟩ := vacuum_device n
  let V₀ := (1/2:ℝ) • (1 : Mat (D n))
  have dev (j : ℕ) : ∃ (W : Mat (D n)) (P : Device n), IsGaussianMeasurement P W ∧
      ((H j).PosDef → ∀ (ρ : State (Occupation (Fin n))) (μ : D n → ℝ) (S : Mat (D n)),
        IsGaussianState ρ μ S → ∀ a : ℝ, 1≤a → (H j-S).PosSemidef → (a • S-H j).PosSemidef →
        (Real.sqrt a • S-W).PosSemidef) := by
    by_cases hj : (H j).PosDef
    · obtain ⟨W,P,hP,h⟩ := balance _ hj
      exact ⟨W,P,hP,fun _ => h⟩
    · exact ⟨V₀,P₀,hP₀,fun hp => (hj hp).elim⟩
  choose W P hP hb using dev
  let w : ℕ → Mat (D n) := Nat.rec V₀ (fun j _ => W j)
  let p : ℕ → Device n := Nat.rec P₀ (fun j _ => P j)
  have hp (k) : IsGaussianMeasurement (p k) (w k) := by cases k with
    | zero => exact hP₀
    | succ k => exact hP k
  let select (X : Mat (D n)) := if X.PosDef then (index X).succ else 0
  have ms : Measurable select := Measurable.ite measurable_pd (measurable_of_countable Nat.succ |>.comp mindex) measurable_const
  let ker (A : FMat n) : Kernel (Mat (D n)) (Space n) := if IsDensity A then
    ⟨fun X => (p (select X)).law A, (measurable_of_countable fun k => (p k).law A).comp ms⟩ else Kernel.const _ (Measure.dirac 0)
  let F : Readouts n := {
    W := w ∘ select
    P := p ∘ select
    mW := (measurable_of_countable w).comp ms
    physical := fun X => hp _
    K := ker
    markov := by
      intro A
      dsimp [ker]
      split
      · exact ⟨fun X => (p _).law_prob _ ‹_›⟩
      · infer_instance
    born := by intro A hA X; simp [ker,hA] }
  refine ⟨F,?_,?_⟩
  · have hz : ¬(0:Mat (D n)).PosDef := by
      intro h
      have hh := h.diag_pos (i:=Sum.inl (⟨0,by omega⟩ : Fin n))
      simpa using hh
    simp [F,select,hz,w,V₀]
  · intro ρ μ S hg X a ha hlo hhi
    have hs := (gaussian_overlap _ _ _ _ _ _ hg hg).1
    have hx : X.PosDef := by simpa using hs.add_posSemidef hlo
    obtain ⟨h₁,h₂,h₃⟩ := hgrid X hx
    have h₄ : (H (index X)-S).PosSemidef := by convert h₁.add hlo using 1; abel
    have h₅ : (a • S-H (index X)).PosSemidef := by
      convert (hhi.smul (show 0 ≤ (20/19:ℝ) by norm_num)).add h₂ using 1
      module
    have hu := hb (index X) h₃ ρ μ S hg a (by linarith) h₄ h₅
    simpa [F,select,hx,w] using hu

end
end Calibrated
end

section
open Matrix RelativeGaussian
open scoped Matrix MatrixOrder BigOperators
namespace BalancedSeed

/-- Order reversal of matrix inversion, in Loewner form. -/
lemma comparison_inverse {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℝ) (hA : A.PosDef) (hB : B.PosDef) (c : ℝ) (hc : 0 < c)
    (hab : (c • B-A).PosSemidef) : (c • A⁻¹-B⁻¹).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(hA.inv.isHermitian.smul (IsSelfAdjoint.all _)).sub hB.inv.isHermitian,?_⟩
  intro x
  have hh := BosonicLearn.loewner_inv_form_le A B hA hB c hc hab x
  simpa [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,sub_nonneg] using hh

lemma isotropic_bound {d : Type} [Fintype d] [DecidableEq d]
    (S Ω : Matrix d d ℝ) (hS : S.PosDef) (hΩ : Ωᵀ*Ω=1) (E : ℝ) (hE : 0<E)
    (he : (E • (1:Matrix d d ℝ)-S).PosSemidef)
    (hphys : (S - (1/4:ℝ) • (Ωᵀ*S⁻¹*Ω)).PosSemidef) :
    ((2*E) • S-(1/2:ℝ) • (1:Matrix d d ℝ)).PosSemidef := by
  have h := comparison_inverse S 1 hS Matrix.PosDef.one E hE he
  have hr := h.conjTranspose_mul_mul_same Ω
  have hc : Ωᴴ = Ωᵀ := by simp
  rw [hc,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,inv_one,
    Matrix.mul_one,hΩ] at hr
  convert (hphys.smul (show 0≤2*E by positivity)).add (hr.smul (show 0 ≤ (1/2:ℝ) by norm_num)) using 1
  module

/-- A Riccati equation controls the balanced covariance without a matrix square-root inequality. -/
lemma covariance_balance {d : Type} [Fintype d] [DecidableEq d]
    (S H W : Matrix d d ℝ) (hS : S.PosDef) (hH : H.PosDef) (hW : W.PosDef)
    (a : ℝ) (ha : 0<a) (hcap : (a • S-H).PosSemidef)
    (hroot : (S-W*H⁻¹*W).PosSemidef) : (Real.sqrt a • S-W).PosSemidef := by
  have hi := comparison_inverse H S hH hS a ha hcap
  have hx := hi.mul_mul_conjTranspose_same W
  rw [hW.isHermitian.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at hx
  have h1 : (a • S-W*S⁻¹*W).PosSemidef := by convert (hroot.smul ha.le).add hx using 1; module
  obtain ⟨T,e,hT,he,hw,hs⟩ := sim_congr W S hW hS
  have ht := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have ht' := (Matrix.isUnit_iff_isUnit_det Tᴴ).mp (by simpa using hT)
  have hWV : W*S⁻¹*W = T*diagonal (fun i => (e i)^2)*Tᴴ := by
    rw [hw,hs,Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ ht',Matrix.nonsing_inv_mul_cancel_left _ _ ht]
    rw [← Matrix.mul_assoc (diagonal e) (diagonal e), Matrix.diagonal_mul_diagonal]
    congr 3; funext i; ring
  have decomp (c : ℝ) (z : d → ℝ) :
      c • S - T*diagonal z*Tᴴ = T*diagonal (fun i => c-z i)*Tᴴ := by
    have heq : diagonal (fun i => c-z i) = c • (1:Matrix d d ℝ)-diagonal z := by
      ext i j
      by_cases hij : i=j
      · subst j; simp
      · simp [hij]
    rw [hs,heq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  rw [hWV,decomp] at h1
  have hdiag : (diagonal (fun i => a-(e i)^2)).PosSemidef := hT.posSemidef_star_right_conjugate_iff.mp h1
  rw [hw,decomp]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  have hi := (Matrix.posSemidef_diagonal_iff.mp hdiag) i
  have hsq := Real.sq_sqrt ha.le
  nlinarith [Real.sqrt_nonneg a, he i]
end BalancedSeed
end

section
open Matrix BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix MatrixOrder
namespace BalancedSeed

abbrev G (n : ℕ) := Fin n ⊕ Fin n
def Ω (n : ℕ) : Matrix (G n) (G n) ℝ := fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
lemma omega_J (n : ℕ) : Ω n = - J (Fin n) ℝ := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Ω,Matrix.J]
lemma omega_skew (n : ℕ) : (Ω n)ᵀ = -Ω n := by simp [omega_J]
lemma omega_squared (n : ℕ) : Ω n*Ω n = -1 := by simp [omega_J,J_squared]
lemma omega_orthogonal (n : ℕ) : (Ω n)ᵀ * Ω n = 1 := by rw [omega_skew,neg_mul,omega_squared,neg_neg]

lemma start_covariance {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : G n → ℝ) (S : Matrix (G n) (G n) ℝ)
    (hg : IsGaussianState ρ μ S) (E : ℝ) (hE : 0<E) (hbound : (E • (1:Matrix (G n) (G n) ℝ)-S).PosSemidef) :
    ((2*E) • S - (1/2:ℝ) • 1).PosSemidef :=
  isotropic_bound S (Ω n) (gaussian_overlap ρ ρ μ μ S S hg hg).1 (omega_orthogonal n) E hE hbound
    (gaussian_covariance_uncertainty ρ μ S hg)

/-- Construct the balanced covariance using a positive square root of the squared
skew form. The two displayed identities implement the symplectic purity constraint
and the Riccati equation used in the Loewner bound. -/
lemma riccati_covariance {n : ℕ} (H : Matrix (G n) (G n) ℝ) (hH : H.PosDef) :
    ∃ W : Matrix (G n) (G n) ℝ, W.PosDef ∧ W*Ω n*W = (1/4:ℝ) • Ω n ∧
      W*H⁻¹*W = (1/4:ℝ) • ((Ω n)ᵀ*H⁻¹*Ω n) := by
  let A := CFC.sqrt H
  have hA : A.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt H hH.isStrictlyPositive)
  have hA2 : A*A = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have ha := hA.isUnit
  have had := (Matrix.isUnit_iff_isUnit_det A).mp ha
  have hai := hA.inv.isUnit
  have hJ : IsUnit (Ω n) := ⟨⟨Ω n,-Ω n,by rw [mul_neg,omega_squared,neg_neg],by rw [neg_mul,omega_squared,neg_neg]⟩,rfl⟩
  let B := A⁻¹*Ω n*A⁻¹
  have hB : IsUnit B := (hai.mul hJ).mul hai
  have hbsk : Bᴴ = -B := by
    dsimp [B]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hA.inv.isHermitian.eq]
    have hj : (Ω n)ᴴ= -(Ω n) := by simpa using omega_skew n
    simp only [hj,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  let C := Bᴴ*B
  have hC : C.PosDef := (Matrix.posSemidef_conjTranspose_mul_self B).posDef_iff_isUnit.mpr (hB.star.mul hB)
  let D := CFC.sqrt C
  have hD : D.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt C hC.isStrictlyPositive)
  have hD2 : D*D = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hBC : Commute C B := by
    dsimp [C,Commute,SemiconjBy]
    rw [hbsk,neg_mul,neg_mul,mul_neg,Matrix.mul_assoc]
  have hBD : Commute D B := by
    dsimp [D]
    rw [CFC.sqrt_eq_cfc]
    exact hBC.cfc_nnreal _
  let E := A*D*A
  have hE : E.PosDef := by
    have hh : (A*D*Aᴴ).PosDef := ha.posDef_star_right_conjugate_iff.mpr hD
    simpa only [hA.isHermitian.eq] using hh
  have hInv : H⁻¹ = A⁻¹*A⁻¹ := by rw [←hA2,Matrix.mul_inv_rev]
  have hric : E*H⁻¹*E = (Ω n)ᵀ*H⁻¹*Ω n := by
    have h0 : E*H⁻¹*E = A*C*A := by
      dsimp [E]
      rw [hInv,←hD2]
      simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ had,Matrix.nonsing_inv_mul_cancel_left _ _ had]
    rw [h0,hInv]
    dsimp [C,B]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hA.inv.isHermitian.eq]
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ had,Matrix.nonsing_inv_mul _ had,Matrix.mul_one]
    simp
  have htemp : B*(A*Ω n*A) = -1 := by
    dsimp [B]
    simp only [Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ had]
    rw [←Matrix.mul_assoc (Ω n) (Ω n),omega_squared,neg_mul,Matrix.one_mul,
      Matrix.mul_neg,Matrix.nonsing_inv_mul _ had]
  have htemp' : (A*Ω n*A)*B = -1 := by
    dsimp [B]
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ had]
    rw [←Matrix.mul_assoc (Ω n) (Ω n),omega_squared,neg_mul,Matrix.one_mul,
      Matrix.mul_neg,Matrix.mul_nonsing_inv _ had]
  have hmid : A*Ω n*A = -B⁻¹ := by
    have h' := congrArg (B⁻¹*·) htemp
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det B).mp hB),Matrix.mul_neg,Matrix.mul_one] using h'
  have hdinv : D * B⁻¹ = B⁻¹ * D := by
    have h := congrArg (fun X => B⁻¹*X*B⁻¹) hBD.eq.symm
    have hp := (Matrix.isUnit_iff_isUnit_det B).mp hB
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hp,Matrix.mul_one,
      Matrix.nonsing_inv_mul_cancel_left _ _ hp] using h
  have hcomp : D*(A*Ω n*A)*D = B := by
    rw [hmid, Matrix.mul_neg,neg_mul,hdinv, Matrix.mul_assoc,hD2]
    dsimp [C]
    rw [hbsk,neg_mul,Matrix.mul_neg,neg_neg,Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det B).mp hB)]
  have hΩ : E*Ω n*E = Ω n := by
    calc E*Ω n*E = A*(D*(A*Ω n*A)*D)*A := by dsimp [E]; noncomm_ring
         _ = A*B*A := by rw [hcomp]
         _ = _ := by dsimp [B]; simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ had,
           Matrix.nonsing_inv_mul _ had,Matrix.mul_one]
  refine ⟨(1/2:ℝ) • E, hE.smul (by norm_num),?_,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hΩ]; norm_num
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hric]; norm_num

lemma balanced_bound {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : G n → ℝ) (S H W : Matrix (G n) (G n) ℝ)
    (hg : IsGaussianState ρ μ S) (hH : H.PosDef) (hW : W.PosDef)
    (hf : W*H⁻¹*W = (1/4:ℝ) • ((Ω n)ᵀ*H⁻¹*Ω n))
    (a : ℝ) (ha : 1≤a) (hSlo : (H-S).PosSemidef) (hShi : (a • S-H).PosSemidef) :
    (Real.sqrt a • S-W).PosSemidef := by
  have hS := (gaussian_overlap ρ ρ μ μ S S hg hg).1
  apply covariance_balance S H W hS hH hW a (by linarith) hShi
  rw [hf]
  have hi := comparison_inverse S H hS hH 1 (by norm_num) (by simpa using hSlo)
  simp only [one_smul] at hi
  have hh := hi.conjTranspose_mul_mul_same (Ω n)
  have hΩ : (Ω n)ᴴ=(Ω n)ᵀ := by simp
  rw [hΩ,Matrix.mul_sub,Matrix.sub_mul] at hh
  have hw : (S - (1/4:ℝ) • ((Ω n)ᵀ*S⁻¹*Ω n)).PosSemidef := gaussian_covariance_uncertainty ρ μ S hg
  convert hw.add (hh.smul (show 0 ≤ (1/4:ℝ) by norm_num)) using 1
  module
end BalancedSeed
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix

namespace Calibrated

/-- Inflation of an empirical total covariance constructs a one-sided proxy for S. -/
lemma proxy_interval {d : Type} [Fintype d] [DecidableEq d]
    (S V C : Mat d) (hS : S.PosSemidef) (hV : V.PosSemidef) (r ζ : ℝ) (hr : 2 ≤ r)
    (hz : ζ ≤ 1/8) (hv : (r • S-V).PosSemidef)
    (hlo : (C-(1-ζ) • (S+V)).PosSemidef) (hup : ((1+ζ) • (S+V)-C).PosSemidef) :
    ((8/7:ℝ) • C-V-S).PosSemidef ∧ ((19/20*r) • S-((8/7:ℝ) • C-V)).PosSemidef := by
  have hscale : 0 ≤ (1-ζ)*(8/7:ℝ)-1 := by linarith
  have hlo' := (hlo.smul (show 0 ≤ (8/7:ℝ) by norm_num)).add ((hS.add hV).smul hscale)
  have hscale' : 0 ≤ 9/7-(1+ζ)*(8/7:ℝ) := by linarith
  have hup' := (hup.smul (show 0 ≤ (8/7:ℝ) by norm_num)).add ((hS.add hV).smul hscale')
  have hrem : 0 ≤ (19/20:ℝ)*r-9/7-(2/7:ℝ)*r := by linarith
  constructor
  · convert hlo' using 1
    module
  · convert (hup'.add (hv.smul (show 0 ≤ (2/7:ℝ) by norm_num))).add (hS.smul hrem) using 1
    module

def goodSet {n L : ℕ} (s : Stage n L) (S : Mat (D n)) (r : ℝ) : Set (Hist (Space n) L) :=
  {h | (r • S-s.w h).PosSemidef}

lemma measurable_goodSet {n L : ℕ} (s : Stage n L) (S : Mat (D n)) (r : ℝ) :
    MeasurableSet (goodSet s S r) := by
  apply MeasurableSet.preimage closed_psd.measurableSet
  apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
  exact measurable_const.sub ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp s.meas))

theorem contraction {n L : ℕ} (s : Stage n L) (F : Readouts n) (B : ℕ) (hB : 1 ≤ B)
    (ρ : State (Occupation (Fin n))) (μ : D n → ℝ) (S : Mat (D n)) (hρ : IsGaussianState ρ μ S)
    (balance : ∀ H : Mat (D n), ∀ a : ℝ, 2 ≤ a → (H-S).PosSemidef → ((19/20*a) • S-H).PosSemidef →
      (Real.sqrt a • S-F.W H).PosSemidef)
    (r t p : ℝ) (hr : 2 ≤ r) (ht : 0 ≤ t)
    (hz : let χ : ℝ := Real.sqrt (2*n)+t; 2*χ/Real.sqrt B+2*χ^2/B ≤ 1/8)
    (hprev : ENNReal.ofReal p ≤ (sequentialLaw (s.R.round ρ.coefficients) L (Nat.le_succ L)) (goodSet s S r)) :
    (1 - ENNReal.ofReal (3*Real.exp (-t^2/2)))*ENNReal.ofReal p ≤
    (sequentialLaw ((step s F B).R.round ρ.coefficients) (L+B) (Nat.le_succ _))
      (goodSet (step s F B) S (Real.sqrt r)) := by
  let π := sequentialLaw (s.R.round ρ.coefficients) L (Nat.le_succ L)
  let K := s.R.round ρ.coefficients (Fin.last L)
  let q := 1 - ENNReal.ofReal (3*Real.exp (-t^2/2))
  let A : Set (Hist (Space n) L × Hist (Space n) B) := {p | (Real.sqrt r • S-F.W (proxy s B p)).PosSemidef}
  have mA : MeasurableSet A := by
    apply MeasurableSet.preimage closed_psd.measurableSet
    have m := F.mW.comp (measurable_proxy s B)
    apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
    exact measurable_const.sub ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp m))
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator mA
  have hS := (gaussian_overlap ρ ρ μ μ S S hρ hρ).1
  have prob (h : Hist (Space n) L) (hh : h ∈ goodSet s S r) :
      q ≤ ∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin B => K h) := by
    have hl : K h = multivariateGaussian (WithLp.toLp 2 μ) (S+s.w h) :=
      (s.R.round_born _ ρ.density _ _).trans (gaussian_measurement_law _ _ (s.last h) ρ μ S hρ)
    obtain ⟨seed,hs,_⟩ := s.last h
    have hpsd := (gaussian_overlap (seed 0) (seed 0) _ _ _ _ (hs 0) (hs 0)).1.posSemidef
    have hi (y : Hist (Space n) B) : f (h,y) = (Prod.mk h ⁻¹' A).indicator (fun _ => (1:ℝ≥0∞)) y := by
      by_cases hy : (h,y) ∈ A <;> simp [f,Set.indicator,hy]
    simp_rw [hi]
    rw [lintegral_indicator_const (measurable_prodMk_left mA),one_mul,hl]
    apply (BosonicLearn.gaussian_sample_concentration B hB t ht μ (S+s.w h) (hS.add_posSemidef hpsd)).trans
    apply measure_mono
    intro y hy
    let ζ := 2*(Real.sqrt (2*n)+t)/Real.sqrt B+2*(Real.sqrt (2*n)+t)^2/B
    have hsamp : (empiricalCov B y - (1-ζ) • (S+s.w h)).PosSemidef ∧
        ((1+ζ) • (S+s.w h)-empiricalCov B y).PosSemidef := hy.2
    have hc := proxy_interval S (s.w h) (empiricalCov B y) hS.posSemidef hpsd r ζ hr hz hh hsamp.1 hsamp.2
    exact balance (proxy s B (h,y)) r (by linarith) hc.1 hc.2
  have mG := measurable_goodSet (step s F B) S (Real.sqrt r)
  have hEq : goodSet (step s F B) S (Real.sqrt r) = cut L B ⁻¹' A := rfl
  have hm := measurable_goodSet s S r
  have hb := law_append (repeatReadout s.R B) F (proxy s B ∘ cut L B)
    ((measurable_proxy s B).comp (measurable_cut _ _)) ρ.coefficients (L+B) le_rfl
  have heqLaw : sequentialLaw ((step s F B).R.round ρ.coefficients) (L+B) (Nat.le_succ _) = transcriptLaw (repeatReadout s.R B) ρ.coefficients := hb
  rw [heqLaw, hEq, ← lintegral_indicator_one (measurable_cut _ _ mA)]
  have hfi : (cut L B ⁻¹' A).indicator (1 : Hist (Space n) (L+B) → ℝ≥0∞) = fun x => f (cut L B x) := by
    funext x
    by_cases hx : cut L B x ∈ A <;> simp [f,Set.indicator,hx]
  rw [hfi]
  change q * ENNReal.ofReal p ≤ ∫⁻ x, f (takeHist _ x,lastHist L B x) ∂transcriptLaw (repeatReadout s.R B) ρ.coefficients
  rw [repeated_integral s.R B ρ.coefficients f mf]
  calc
    _ ≤ q * π (goodSet s S r) := mul_le_mul_right hprev _
    _ = ∫⁻ h, (goodSet s S r).indicator (fun _ => q) h ∂π := (lintegral_indicator_const hm _).symm
    _ ≤ _ := lintegral_mono fun h => by
      by_cases hh : h ∈ goodSet s S r
      · simpa [hh] using prob h hh
      · simp [Set.indicator_of_notMem hh]

end Calibrated
end

section
open Real
namespace Calibrated

noncomputable def stages (E : ℝ) : ℕ := ⌈4*log (log E)⌉₊
noncomputable def deviation (k : ℕ) : ℝ := sqrt (2 * log (18*((k:ℝ)+1)))
noncomputable def replications (n k : ℕ) : ℕ := ⌈1024*(sqrt (2*n)+deviation k)^2⌉₊
noncomputable def ratio (E : ℝ) (j : ℕ) : ℝ := max 2 (exp (log (2*E) / 2^j))
noncomputable def failure (k : ℕ) : ℝ := 1/(6*((k:ℝ)+1))

lemma schedule (n : ℕ) (hn : 1 ≤ n) (E : ℝ) (hE : 16 ≤ E) :
    let k := stages E
    let B := replications n k
    let t := deviation k
    1 ≤ B ∧ 0 ≤ t ∧ 3*exp (-t^2/2) = failure k ∧
    (let χ : ℝ := sqrt (2*n)+t; 2*χ/sqrt B+2*χ^2/B ≤ 1/8) ∧
    (k:ℝ)*B ≤ 200000 * (((n:ℝ) + log (log (log E))) * log (log E)) ∧
    ratio E 0 = 2*E ∧ ratio E k = 2 := by
  let u := log (log E)
  let k := stages E
  let t := deviation k
  let B := replications n k
  let χ := sqrt (2*n)+t
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hEP : 0 < E := by linarith
  have hlog : exp 1 ≤ log E := by
    have h16 := log_le_log (by norm_num : (0:ℝ)<16) hE
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow] at h16
    norm_num at h16
    linarith only [h16,log_two_gt_d9,exp_one_lt_d9]
  have hu : 1 ≤ u := (le_log_iff_exp_le ((exp_pos _).trans_le hlog)).mpr hlog
  have hu0 : 0 < u:= by linarith
  have hk₁ : 4*u ≤ k := Nat.le_ceil _
  have hk₂ : (k:ℝ) ≤ 5*u := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4*u by positivity)
    change (k:ℝ) < 4*u+1 at h
    linarith
  have h18 : 1 ≤ 18*((k:ℝ)+1) := by linarith [show (0:ℝ) ≤ k by positivity]
  have hlog18 : 0 ≤ log (18*((k:ℝ)+1)) := log_nonneg h18
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = 2*log (18*((k:ℝ)+1)) := sq_sqrt (by positivity)
  have hχ0 : 0 < χ := add_pos_of_pos_of_nonneg (sqrt_pos.mpr (by positivity)) ht
  have hB := Nat.le_ceil (1024*χ^2)
  change 1024*χ^2 ≤ (B:ℝ) at hB
  have hBp : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity : 0 < 1024*χ^2) hB
  have hB' : 1 ≤ B := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hBp.ne'))
  have hBcap := Nat.ceil_lt_add_one (show 0 ≤ 1024*χ^2 by positivity)
  change (B:ℝ)<1024*χ^2+1 at hBcap
  have hχB : 32*χ ≤ sqrt B := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt hBp.le]; nlinarith
  have hfail : 3*exp (-t^2/2) = failure k := by
    rw [ht2,show -(2*log (18*((k:ℝ)+1)))/2 = -log (18*((k:ℝ)+1)) by ring,
      exp_neg,exp_log (by positivity)]
    dsimp [failure]; field_simp; ring
  have hz : 2*χ/sqrt B+2*χ^2/B ≤ 1/8 := by
    let x := χ/sqrt B
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1/32 := (div_le_iff₀ (sqrt_pos.mpr hBp)).mpr (by linarith)
    have hx2 : χ^2/(B:ℝ) = x^2 := by dsimp [x]; rw [div_pow,sq_sqrt hBp.le]
    rw [mul_div_assoc,mul_div_assoc,hx2]
    change 2*x + 2*x^2 ≤ 1/8
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have hlogk : log (18*((k:ℝ)+1)) ≤ 6+log u := by
    have hbound : 18*((k:ℝ)+1) ≤ 108*u := by linarith
    have hh := log_le_log (by positivity : 0 < 18*((k:ℝ)+1)) hbound
    rw [log_mul (by norm_num) hu0.ne'] at hh
    have h108 : log 108 ≤ 6 := by
      have hx : (108:ℝ) ≤ 2^7 := by norm_num
      have := log_le_log (by norm_num : (0:ℝ)<108) hx
      rw [log_pow] at this; norm_num at this; linarith only [this, log_two_lt_d9]
    linarith
  have hχcap : χ^2 ≤ 4*(n:ℝ)+4*(6+log u) := by
    dsimp [χ]
    nlinarith [sq_nonneg (sqrt (2*(n:ℝ))-t), sq_sqrt (show 0 ≤ 2*(n:ℝ) by positivity)]
  have hlogu : 0 ≤ log u := log_nonneg hu
  have hBc : (B:ℝ) ≤ 40000*((n:ℝ)+log u) := by linarith
  have hcost : (k:ℝ)*B ≤ 200000*(((n:ℝ)+log u)*u) := by
    nlinarith [mul_le_mul hk₂ hBc (show 0 ≤ (B:ℝ) by positivity) (show 0 ≤ 5*u by positivity)]
  have hratio : ratio E k = 2 := by
    have h2 : (0:ℝ)<log 2 := log_pos (by norm_num)
    have he' : 2 ≤ log E := by linarith [exp_one_gt_d9]
    have hL : log (2*E) ≤ (log E)^2*log 2 := by
      rw [log_mul (by norm_num) hEP.ne']
      have hg : 2.7 ≤ log E := by linarith [exp_one_gt_d9]
      have hsq : 2.7 * log E ≤ (log E)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ log E by linarith)]
      have hp := mul_nonneg (by linarith [log_two_gt_d9] : 0 ≤ log 2 - 0.69) (sq_nonneg (log E))
      linarith [log_two_lt_d9]
    have hstep : 2*u ≤ (k:ℝ)*log 2 := by
      have hp := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (show 0 ≤ (k:ℝ) by positivity)
      linarith
    have hs := exp_le_exp.mpr hstep
    have h2k : (log E)^2 ≤ (2:ℝ)^k := by
      rw [show 2*u = u+u by ring,exp_add,exp_log (by linarith : 0 < log E),
        ← Real.log_pow,exp_log (by positivity)] at hs
      simpa [pow_two] using hs
    dsimp [ratio]
    apply max_eq_left
    apply (le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^k)).mpr
    nlinarith [mul_le_mul_of_nonneg_right h2k h2.le]
  refine ⟨hB',ht,hfail,hz,hcost,?_,hratio⟩
  simp [ratio,exp_log (by positivity : 0 < 2*E)]
  linarith

lemma ratio_ge (E : ℝ) (j : ℕ) : 2 ≤ ratio E j := le_max_left _ _

lemma ratio_contract (E : ℝ) (j : ℕ) : Real.sqrt (ratio E j) ≤ ratio E (j+1) := by
  let a := Real.exp (log (2*E)/2^j)
  let b := Real.exp (log (2*E)/2^(j+1))
  have hb : 0 < b := exp_pos _
  have hsq : b^2 = a := by
    dsimp [a,b]
    rw [pow_two,← exp_add]
    congr 1
    rw [pow_succ]
    field_simp; ring
  change sqrt (max 2 a) ≤ max 2 b
  apply (sqrt_le_left (by positivity)).mpr
  apply max_le
  · have h := le_max_left (2:ℝ) b
    nlinarith [sq_nonneg (max 2 b-2)]
  · rw [← hsq]
    exact (sq_le_sq₀ hb.le (by positivity)).mpr (le_max_right _ _)
end Calibrated
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix
namespace Calibrated

lemma realizable_readout (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : Readouts n, F.W 0 = (1/2:ℝ) • (1:Mat (D n)) ∧
    ∀ (ρ : State (Occupation (Fin n))) (μ : D n → ℝ) (S : Mat (D n)),
      IsGaussianState ρ μ S → ∀ H : Mat (D n), ∀ a : ℝ, 2 ≤ a → (H-S).PosSemidef →
        ((19/20*a) • S-H).PosSemidef → (Real.sqrt a • S-F.W H).PosSemidef := by
  apply readout_table n hn
  intro H hH
  obtain ⟨W,hW,hpure,hriccati⟩ := BalancedSeed.riccati_covariance H hH
  obtain ⟨σ,hσ,hpσ⟩ := BosonicResources.pure_covariance_realization W hW hpure
  obtain ⟨P,hP⟩ := GaussianSeedPOVM.exists_of_pure σ W hσ hpσ
  exact ⟨W,P,hP, fun ρ μ S hg => BalancedSeed.balanced_bound ρ μ S H W hg hH hW hriccati⟩

noncomputable def iterate {n : ℕ} (F : Readouts n) (E : ℝ) (B : ℕ) :
    (j : ℕ) → Stage n (B*j)
  | 0 => zeroStage F 0
  | j+1 => step (iterate F E B j) F B

lemma iterate_success {n : ℕ} (F : Readouts n) (hn : 1 ≤ n) (E : ℝ) (hE : 16 ≤ E)
    (ρ : State (Occupation (Fin n))) (μ : D n → ℝ) (S : Mat (D n)) (hρ : IsGaussianState ρ μ S)
    (hS : S.PosSemidef)
    (init : ((2*E) • S - F.W 0).PosSemidef)
    (bal : ∀ H : Mat (D n), ∀ a : ℝ, 2 ≤ a → (H-S).PosSemidef →
      ((19/20*a) • S-H).PosSemidef → (Real.sqrt a • S-F.W H).PosSemidef)
    (j : ℕ) (hj : j ≤ stages E) :
    let k := stages E
    let B := replications n k
    let s := iterate F E B j
    ENNReal.ofReal (1-(j:ℝ)*failure k) ≤
      (sequentialLaw (s.R.round ρ.coefficients) (B*j) (Nat.le_succ _)) (goodSet s S (ratio E j)) := by
  let k := stages E
  let t := deviation k
  let B := replications n k
  let s := iterate F E B
  obtain ⟨hB,ht,hf,hζ,_,h0,_⟩ := schedule n hn E hE
  have hδ : 0 ≤ failure k := by dsimp [failure]; positivity
  have hδ1 : failure k ≤ 1 := by dsimp [failure]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith
  have hp (j : ℕ) (hj : j ≤ k) : 0 ≤ 1-(j:ℝ)*failure k := by
    have h : (j:ℝ) ≤ k := by exact_mod_cast hj
    unfold failure
    rw [mul_one_div]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  induction j with
  | zero =>
    have hG : goodSet (s 0) S (ratio E 0) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro h
      rw [h0]
      exact init
    change ENNReal.ofReal (1-((0:ℕ):ℝ)*failure k) ≤
      (sequentialLaw ((s 0).R.round ρ.coefficients) (B*0) (Nat.le_succ _)) (goodSet (s 0) S (ratio E 0))
    have := seq_probability ((s 0).R.round ρ.coefficients) ((s 0).R.round_markov ρ.coefficients) (B*0) (Nat.le_succ _)
    rw [hG,measure_univ]
    norm_num
  | succ j ih =>
    have hh := ih (by omega)
    have H := contraction (s j) F B hB ρ μ S hρ bal (ratio E j) t (1-(j:ℝ)*failure k)
      (ratio_ge E j) ht hζ hh
    change _ ≤ (sequentialLaw ((step (s j) F B).R.round ρ.coefficients) _ (Nat.le_succ _))
      (goodSet (step (s j) F B) S (ratio E (j+1)))
    refine le_trans ?_ (H.trans (measure_mono ?_))
    · rw [hf, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      nlinarith [mul_nonneg (show (0:ℝ) ≤ j by positivity) (sq_nonneg (failure k))]
    · intro x hx
      have hh := (hS.smul (sub_nonneg.mpr (ratio_contract E j))).add hx
      change (ratio E (j+1) • S - (step (s j) F B).w x).PosSemidef
      convert hh using 1
      module

end Calibrated

open Calibrated in
theorem solution : 

  ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ E : ℝ, 16 ≤ E →
    ∃ L : ℕ, (L:ℝ) ≤ A * (((n:ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E)) ∧
    ∃ Sch : AdaptiveScheme n (L+1) (EuclideanSpace ℝ (Fin n ⊕ Fin n)), IsGaussianScheme Sch ∧
    ∃ V : (Fin L → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
    (∀ i j, Measurable (fun h => V h i j)) ∧
    (∀ h, IsGaussianMeasurement (Sch.povm (Fin.last L) h) (V h)) ∧
    ∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
      (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      IsGaussianState ρ μ S → (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
      ENNReal.ofReal (5/6) ≤ (sequentialLaw (Sch.round ρ.coefficients) L (Nat.le_succ L))
        {h | ((2:ℝ) • S - V h).PosSemidef}  := by
  refine ⟨200000, by norm_num, ?_⟩
  intro n hn E hE
  obtain ⟨F,hF,hbal⟩ := realizable_readout n hn
  let k := stages E
  let B := replications n k
  let s := iterate F E B k
  obtain ⟨_,_,_,_,cost,_,hfinal⟩ := schedule n hn E hE
  refine ⟨B*k, ?_, s.R,s.gauss,s.w,?_,s.last,?_⟩
  · simpa [B,k,Nat.cast_mul,mul_comm] using cost
  · intro i j
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp s.meas)
  · intro ρ μ S hρ hE'
    have hi := BalancedSeed.start_covariance ρ μ S hρ E (by linarith) hE'
    have hb := hbal ρ μ S hρ
    have hS := (gaussian_overlap ρ ρ μ μ S S hρ hρ).1.posSemidef
    have success := iterate_success F hn E hE ρ μ S hρ hS (by simpa only [hF] using hi) hb k le_rfl
    change ENNReal.ofReal (1-(k:ℝ)*failure k) ≤
      (sequentialLaw (s.R.round ρ.coefficients) _ _) (goodSet s S (ratio E k)) at success
    rw [show ratio E k = 2 from hfinal] at success
    refine (ENNReal.ofReal_le_ofReal ?_).trans success
    unfold Calibrated.failure
    rw [mul_one_div]
    have hδ : (k:ℝ)/(6*((k:ℝ)+1)) ≤ 1/6 := (div_le_iff₀ (by positivity)).mpr (by ring_nf; linarith)
    linarith
end
