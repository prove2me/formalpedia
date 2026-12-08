-- Prove2me | solution 1 for AgnGaussTomo.gaussian_seed_uniform_realization
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:56:54.032964+00:00
-- url     : https://prove2.me/submissions/945908a5-1fe6-4f2a-b316-84ad81344e00

import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Theorems.hex_09.hex_ea.Thm_BosonicLearn_fockPOVM_postprocess
import Theorems.hex_9b.hex_b3.Thm_BosonicLearn_born_truncation
import Mathlib
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_7d.hex_8e.Thm_BosonicLearn_fockPOVM_of_effect
import Theorems.hex_66.hex_8b.Thm_BosonicLearn_gaussianAt_of_characteristic
import Theorems.hex_c1.hex_a8.Thm_BosonicLearn_isDensity_of_posSemidef
import Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval

/-! The pure-seed measurement construction is reused from the public solution to
BosonicResources’ adaptive Gaussian readout bound. Weyl–Parseval gives normalization. -/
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
theorem displaced_resolution {n : ℕ} (ρ : State (Occupation (Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hρ : IsGaussianState ρ 0 V) (hp : IsPure ρ) :
    ∃ (P : FockPOVM (Occupation (Fin n)) (Coord n)) (R : Coord n → State (Occupation (Fin n))),
      (∀ x, IsGaussianState (R x) x.ofLp V) ∧
      (∀ B, MeasurableSet B → ∀ i j, P.effect B i j = ((1/(2*Real.pi)^n : ℝ):ℂ) * ∫ x in B, (R x).coefficients i j) ∧
      ∀ x i j, (R x).coefficients i j = ∑' a, ∑' b, AgnGaussTomo.dispOp x.ofLp i a * ρ.coefficients a b * star (AgnGaussTomo.dispOp x.ofLp j b) := by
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
  refine ⟨P,R,hGauss,fun B _ i j => hP B i j,?_⟩
  intro x i j
  have hk (u v : Occupation (Fin n)) : AgnGaussTomo.dispOp x.ofLp u v = Kd (zOf (meanIdx x)) u v := by
    unfold AgnGaussTomo.dispOp QAlgorithms.Papers.Independent.Claimed50.P47.weylKernel Kd
    apply Finset.prod_congr rfl; intro k _
    congr 1
    simp [QAlgorithms.Papers.Independent.Claimed50.P47.weylArgument,zOf,meanIdx,quadrature,add_comm]
  rw [hcoef,hψ]
  simp_rw [hk]
  have entry (a b : Occupation (Fin n)) :
      Kd (zOf (meanIdx x)) i a * rankOne ψ a b * star (Kd (zOf (meanIdx x)) j b) =
        (ψ a * Kd (zOf (meanIdx x)) i a) * star (ψ b * Kd (zOf (meanIdx x)) j b) := by
    simp only [rankOne,star_mul']; ring
  simp_rw [entry,tsum_mul_left,← tsum_star,tsum_mul_right]
  rw [(Dop_apply _ ψ i).tsum_eq,(Dop_apply _ ψ j).tsum_eq]
  rfl

end
end GaussianSeedPOVM

end
end


namespace GaussianSeedBorn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic varianceForm meanForm)
open QAlgorithms.RealRegisters (Hilbert)

noncomputable section

/-!
# Born rule for a Gaussian measurement: the outcome density is `(2π)⁻ⁿ Tr(ρ(ξ,V) ρ)`

Notation: `σ_ξ = seed ξ = ρ(ξ, V)`, `c = (2π)⁻ⁿ`, `T(ξ) = Tr(σ_ξ ρ) = ∑_u ∑_v (σ_ξ)_{uv} ρ_{vu}`,
`T_F(ξ) = ∑_{u,v ∈ F} (σ_ξ)_{uv} ρ_{vu}` for a finite set `F` of Fock indices, and similarly `Tr(Eρ)`, `Tr_F(Eρ)` for
an effect `E`. The hypothesis is `P(B)_{uv} = c ∫_B (σ_ξ)_{uv} dξ`.

1. *Densities are effects* (`dens_effB`). A density operator `X` satisfies `|X_{ij}|² ≤ X_{ii} X_{jj}` (`dens_cs`),
   hence `⟨z, X z⟩ ≤ (∑ᵢ |zᵢ| √X_{ii})² ≤ ‖z‖² Tr X = ‖z‖²` on finitely supported `z`. So every `σ_ξ` satisfies the
   effect bounds of `FockPOVM.effect_form`, exactly as every `P(B)` does.
2. *Regularity in `ξ`* (`entry_eq_integral`, `entry_continuous`). By the Parseval identity for characteristic
   functions applied to `σ` and a matrix unit `|u⟩⟨v|`, `σ_{uv} = c ∫ χ_σ(η) conj(χ_{|u⟩⟨v|}(η)) dη`. For `σ = σ_ξ`,
   `χ(η) = exp(−½ ηᵀVη + i ξ·η)`: the modulus of the integrand does not depend on `ξ`, so by dominated convergence
   `ξ ↦ (σ_ξ)_{uv}` is continuous, in particular measurable.
3. *Integrability in `ξ`* (`diag_integrable`, `entry_integrable`). `c ∫ (σ_ξ)_{uu} dξ = P(ℝ²ⁿ)_{uu} = 1 ≠ 0`, and a
   non-zero Bochner integral forces integrability; `|(σ_ξ)_{uv}| ≤ (σ_ξ)_{uu} + (σ_ξ)_{vv}` gives the off-diagonal
   entries.
4. *Truncated Born sums* (`trunc_born`). By linearity of the integral, `Tr_F(P(B) ρ) = c ∫_B T_F(ξ) dξ`.
5. *Uniform truncation* (`born_truncation`). For every `η > 0` there is a finite `F₀` with
   `|Tr(E ρ) − Tr_{F₀}(E ρ)| ≤ η` for **all** effects `E` at once; by step 1 this applies both to `E = P(B)` (all
   measurable `B`) and to `E = σ_ξ` (all `ξ`). Hence `g = c · Re T_{F₀}` is an integrable function with
   `|c · Re T − g| ≤ cη` everywhere and `|Re Tr(P(B)ρ) − ∫_B g| ≤ η` for every measurable `B`.
6. *From uniform approximation to the density* (`measure_eq_withDensity_of_uniform`). If `ν(B) = p(B)`, `t ≥ 0`, and
   for every `η > 0` there is an integrable `g` with `|t − g| ≤ η` and `|p(B) − ∫_B g| ≤ η` for all `B`, then on every
   set of finite measure `|∫_B t − p(B)| ≤ η (1 + μ(B))`, so `∫_B t = p(B)`; the two measures `ν` and `t·μ` agree on
   sets of finite `μ`-measure, hence everywhere by `σ`-finiteness.
7. *Conclusion* (`solution`): step 6 with `μ` = Lebesgue measure, `ν = P.law ρ`, `t = c · Re T` (non-negative by
   `born_truncation`), `p(B) = Re Tr(P(B) ρ)` (the Born rule `law_born`).
-/

/-! ### Density operators satisfy the effect bounds -/

/-- The bounds of `FockPOVM.effect_form` (the hypothesis of `born_truncation`). -/
private abbrev EffB {I : Type} (E : Matrix I I ℂ) : Prop :=
  ∀ (s : Finset I) (z : I → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * E i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * E i j * z j).re ∧
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * E i j * z j).re ≤ ∑ i ∈ s, ‖z i‖ ^ 2

/-- Diagonal entries of a density operator are real and non-negative. -/
private lemma dens_diag {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i : A) :
    (X i i).im = 0 ∧ 0 ≤ (X i i).re := by
  classical
  have h := hX.2.1 {i} (Pi.single i 1)
  simpa using h

/-- A density operator is Hermitian. -/
private lemma dens_herm {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    X j i = star (X i j) := by
  classical
  by_cases hij : i = j
  · subst hij
    exact (Complex.conj_eq_iff_im.mpr (dens_diag hX i).1).symm
  · have hji : j ≠ i := fun h => hij h.symm
    have hii := (dens_diag hX i).1
    have hjj := (dens_diag hX j).1
    have h1 := (hX.2.1 {i, j} (fun k => if k = i then 1 else if k = j then 1 else 0)).1
    have h2 := (hX.2.1 {i, j} (fun k => if k = i then 1 else if k = j then Complex.I else 0)).1
    simp [Finset.sum_pair hij, hji] at h1 h2
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith

/-- The two-point Cauchy–Schwarz inequality `|X i j|² ≤ X i i * X j j` for a density operator. -/
private lemma dens_cs {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    ‖X i j‖ ^ 2 ≤ (X i i).re * (X j j).re := by
  classical
  by_cases hij : i = j
  · subst hij
    have him := (dens_diag hX i).1
    have : ‖X i i‖ ^ 2 = (X i i).re * (X i i).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
      ring
    rw [this]
  · have hji : j ≠ i := fun h => hij h.symm
    have ha := (dens_diag hX i).2
    have hc := (dens_diag hX j).2
    have hai := (dens_diag hX i).1
    have hci := (dens_diag hX j).1
    have hh := dens_herm hX i j
    set a := (X i i).re with ha_def
    set c := (X j j).re with hc_def
    set t := ‖X i j‖ ^ 2 with ht_def
    have ht : 0 ≤ t := by positivity
    -- the quadratic form at `z i = X i j`, `z j = -l`
    have key : ∀ l : ℝ, 0 ≤ t * a - 2 * l * t + l ^ 2 * c := by
      intro l
      have h1 := (hX.2.1 {i, j} (fun k => if k = i then X i j else if k = j then -(l : ℂ) else 0)).2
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

private lemma dens_diag_sum_le {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (s : Finset A) :
    ∑ i ∈ s, (X i i).re ≤ 1 := by
  rw [← hX.2.2.2]
  exact hX.2.2.1.sum_le_tsum s fun i _ => (dens_diag hX i).2

private lemma dens_entry_le_sqrt {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    ‖X i j‖ ≤ Real.sqrt (X i i).re * Real.sqrt (X j j).re := by
  rw [← Real.sqrt_mul (dens_diag hX i).2]
  exact Real.le_sqrt_of_sq_le (dens_cs hX i j)

/-- An off-diagonal entry of a density operator is dominated by the two diagonal entries. -/
private lemma dens_entry_le_add {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    ‖X i j‖ ≤ (X i i).re + (X j j).re := by
  have h := dens_cs hX i j
  have ha := (dens_diag hX i).2
  have hc := (dens_diag hX j).2
  by_contra hcon
  rw [not_le] at hcon
  have h2 : ((X i i).re + (X j j).re) ^ 2 < ‖X i j‖ ^ 2 :=
    pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
  nlinarith

/-- A density operator satisfies the effect bounds `0 ≤ ⟨z, X z⟩ ≤ ⟨z, z⟩`. -/
private lemma dens_effB {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) : EffB X := by
  intro s z
  refine ⟨(hX.2.1 s z).1, (hX.2.1 s z).2, ?_⟩
  calc (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re
      ≤ ‖∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j‖ := Complex.re_le_norm _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖z i‖ * ‖X i j‖ * ‖z j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (‖z i‖ * Real.sqrt (X i i).re) * (‖z j‖ * Real.sqrt (X j j).re) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h := dens_entry_le_sqrt hX i j
        have h1 := mul_le_mul_of_nonneg_left h (norm_nonneg (z i))
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (z j))
        calc ‖z i‖ * ‖X i j‖ * ‖z j‖
            ≤ ‖z i‖ * (Real.sqrt (X i i).re * Real.sqrt (X j j).re) * ‖z j‖ := h2
          _ = (‖z i‖ * Real.sqrt (X i i).re) * (‖z j‖ * Real.sqrt (X j j).re) := by ring
    _ = (∑ i ∈ s, ‖z i‖ * Real.sqrt (X i i).re) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
    _ ≤ (∑ i ∈ s, ‖z i‖ ^ 2) * ∑ i ∈ s, (Real.sqrt (X i i).re) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ (∑ i ∈ s, ‖z i‖ ^ 2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => by positivity)
        calc ∑ i ∈ s, (Real.sqrt (X i i).re) ^ 2 = ∑ i ∈ s, (X i i).re :=
              Finset.sum_congr rfl fun i _ => Real.sq_sqrt (dens_diag hX i).2
          _ ≤ 1 := dens_diag_sum_le hX s
    _ = ∑ i ∈ s, ‖z i‖ ^ 2 := mul_one _

/-! ### The relabelling of quadratures and the Gaussian characteristic function -/

/-- The bijection from interleaved quadrature labels `(j, 0) = q̂_j`, `(j, 1) = p̂_j` to grouped labels
`inl j = q̂_j`, `inr j = p̂_j`. -/
private def qidx (n : ℕ) : Fin n × Fin 2 ≃ Fin n ⊕ Fin n where
  toFun a := if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1
  invFun s := Sum.elim (fun j => (j, 0)) (fun j => (j, 1)) s
  left_inv := by
    rintro ⟨j, k⟩
    fin_cases k <;> simp
  right_inv := by
    rintro (j | j) <;> simp

private lemma qidx_apply (n : ℕ) (a : Fin n × Fin 2) :
    qidx n a = if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1 := rfl

/-- The characteristic function of the Gaussian state `ρ(μ, S)` is
`χ(ξ) = exp(−½ ξᵀ S' ξ + i μ'·ξ)`, with `S'`, `μ'` the covariance and the mean in interleaved labels. -/
private lemma gaussian_char {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S)
    (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic ρ.coefficients ξ =
      Complex.exp (((-(1 / 2) * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) : ℝ) : ℂ) +
        Complex.I * (((μ ∘ qidx n) ⬝ᵥ ξ : ℝ) : ℂ)) := by
  have hv : -varianceForm
      (fun a b : Fin n × Fin 2 => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
        (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) ξ / 4 =
      -(1 / 2) * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) := by
    have hv2 : varianceForm
        (fun a b : Fin n × Fin 2 => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
          (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) ξ =
        2 * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) := by
      simp only [varianceForm, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, qidx_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hv2]
    ring
  have hm : meanForm (fun a : Fin n × Fin 2 => μ (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)) ξ =
      (μ ∘ qidx n) ⬝ᵥ ξ := by
    simp only [meanForm, dotProduct, Function.comp_apply, qidx_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hχ := h.2 ξ
  rw [hv, hm] at hχ
  exact hχ

/-- The modulus of the characteristic function of a Gaussian state does not depend on the mean. -/
private lemma gaussian_char_norm {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S)
    (η : Fin n × Fin 2 → ℝ) :
    ‖oscillatorCharacteristic ρ.coefficients η‖ =
      Real.exp (-(1 / 2) * (η ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ η))) := by
  rw [gaussian_char h, Complex.norm_exp]
  simp

/-! ### Matrix units and the inversion formula for the entries of a trace-class array -/

/-- The matrix unit `|u⟩⟨v|`. -/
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

/-- The inversion formula: an entry of a density operator is the integral of its characteristic function against the
conjugated characteristic function of a matrix unit. -/
private lemma entry_eq_integral {n : ℕ} (σ : State (Occupation (Fin n))) (u v : Occupation (Fin n)) :
    Integrable (fun η : Fin n × Fin 2 → ℝ => oscillatorCharacteristic σ.coefficients η *
      star (oscillatorCharacteristic (mUnit u v) η)) ∧
    σ.coefficients u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      ∫ η : Fin n × Fin 2 → ℝ, oscillatorCharacteristic σ.coefficients η *
        star (oscillatorCharacteristic (mUnit u v) η) := by
  obtain ⟨-, -, -, -, hint, hpar⟩ :=
    weyl_parseval σ.coefficients (mUnit u v) σ.density.1 (mUnit_traceClass u v)
  refine ⟨hint, ?_⟩
  rw [hpar, mUnit_pairing, ← mul_assoc, ← Complex.ofReal_mul]
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  rw [one_div_mul_cancel hpos.ne', Complex.ofReal_one, one_mul]

/-- The entries of the Gaussian states `ρ(ξ, V)` depend continuously on the mean `ξ`. -/
private lemma entry_continuous {n : ℕ} (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (hseed : ∀ ξ, IsGaussianState (seed ξ) (WithLp.ofLp ξ) V) (u v : Occupation (Fin n)) :
    Continuous (fun ξ => (seed ξ).coefficients u v) := by
  have h1 : (fun ξ => (seed ξ).coefficients u v) = fun ξ => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      ∫ η : Fin n × Fin 2 → ℝ, oscillatorCharacteristic (seed ξ).coefficients η *
        star (oscillatorCharacteristic (mUnit u v) η) :=
    funext fun ξ => (entry_eq_integral (seed ξ) u v).2
  rw [h1]
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun η => ‖oscillatorCharacteristic (seed 0).coefficients η *
    star (oscillatorCharacteristic (mUnit u v) η)‖) ?_ ?_ ?_ ?_
  · intro ξ
    exact (entry_eq_integral (seed ξ) u v).1.aestronglyMeasurable
  · intro ξ
    refine Filter.Eventually.of_forall fun η => ?_
    rw [norm_mul, norm_mul, gaussian_char_norm (hseed ξ), gaussian_char_norm (hseed 0)]
  · exact (entry_eq_integral (seed 0) u v).1.norm
  · refine Filter.Eventually.of_forall fun η => ?_
    have h2 : (fun ξ => oscillatorCharacteristic (seed ξ).coefficients η *
        star (oscillatorCharacteristic (mUnit u v) η)) = fun ξ =>
        Complex.exp (((-(1 / 2) * (η ⬝ᵥ ((V.submatrix (qidx n) (qidx n)) *ᵥ η)) : ℝ) : ℂ) +
          Complex.I * ((((WithLp.ofLp ξ) ∘ qidx n) ⬝ᵥ η : ℝ) : ℂ)) *
          star (oscillatorCharacteristic (mUnit u v) η) :=
      funext fun ξ => by rw [gaussian_char (hseed ξ)]
    rw [h2]
    simp only [dotProduct, Function.comp_apply]
    fun_prop

/-! ### Integrability of the entries of the seed family over the outcome space -/

/-- Diagonal entries: `(2π)⁻ⁿ ∫ ρ(ξ,V)_{uu} dξ = P(ℝ²ⁿ)_{uu} = 1 ≠ 0`, and a non-zero Bochner integral forces
integrability. -/
private lemma diag_integrable {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (heff : ∀ B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet B → ∀ u v : Occupation (Fin n),
      P.effect B u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ in B, (seed ξ).coefficients u v)
    (u : Occupation (Fin n)) :
    Integrable (fun ξ => (seed ξ).coefficients u u) volume := by
  by_contra h
  have h1 := heff Set.univ MeasurableSet.univ u u
  rw [P.effect_univ, Matrix.one_apply_eq, Measure.restrict_univ, integral_undef h, mul_zero] at h1
  exact one_ne_zero h1

/-- All entries: an off-diagonal entry is continuous in `ξ` and dominated by the two diagonal entries. -/
private lemma entry_integrable {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (hseed : ∀ ξ, IsGaussianState (seed ξ) (WithLp.ofLp ξ) V)
    (heff : ∀ B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet B → ∀ u v : Occupation (Fin n),
      P.effect B u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ in B, (seed ξ).coefficients u v)
    (u v : Occupation (Fin n)) :
    Integrable (fun ξ => (seed ξ).coefficients u v) volume := by
  have hu := (diag_integrable P seed heff u).re
  have hv := (diag_integrable P seed heff v).re
  refine Integrable.mono' (hu.add hv) (entry_continuous V seed hseed u v).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  exact dens_entry_le_add (seed ξ).density u v

/-! ### A measure is determined by uniform approximations of its density -/

/-- Let `ν` be a measure with `ν B = p B` on measurable sets, and `t ≥ 0` a function such that for every `η > 0`
there is an integrable `g` with `|t − g| ≤ η` everywhere and `|p B − ∫_B g| ≤ η` for all measurable `B`. If `μ` is
`σ`-finite then `ν` has the density `t` with respect to `μ`. -/
private lemma measure_eq_withDensity_of_uniform {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [SigmaFinite μ] (t : Ω → ℝ) (ht0 : ∀ x, 0 ≤ t x) (p : Set Ω → ℝ)
    (hν : ∀ B, MeasurableSet B → ν B = ENNReal.ofReal (p B))
    (happ : ∀ η : ℝ, 0 < η → ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ x, |t x - g x| ≤ η) ∧
      ∀ B, MeasurableSet B → |p B - ∫ x in B, g x ∂μ| ≤ η) :
    ν = μ.withDensity (fun x => ENNReal.ofReal (t x)) := by
  -- `t` is a pointwise limit of integrable functions
  have htm : AEStronglyMeasurable t μ := by
    choose g hg using fun k : ℕ => happ (1 / ((k : ℝ) + 1)) (by positivity)
    refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop) (f := g)
      (fun k => (hg k).1.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq, abs_sub_comm]
    exact (hg k).2.1 x
  -- on sets of finite measure `t` is integrable with integral `p B`
  have hfin : ∀ B, MeasurableSet B → μ B < ∞ → IntegrableOn t B μ ∧ ∫ x in B, t x ∂μ = p B := by
    intro B hB hBfin
    have hint : IntegrableOn t B μ := by
      obtain ⟨g, hg, hgt, -⟩ := happ 1 one_pos
      have h1 : IntegrableOn (fun x => t x - g x) B μ :=
        Measure.integrableOn_of_bounded hBfin.ne (htm.sub hg.aestronglyMeasurable) (M := 1)
          (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgt x)
      have h2 := h1.add hg.integrableOn
      have e : (fun x => t x - g x) + g = t := by
        funext x
        simp
      rwa [e] at h2
    refine ⟨hint, ?_⟩
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    have hm : 0 ≤ μ.real B := measureReal_nonneg
    obtain ⟨g, hg, hgt, hgp⟩ := happ (ε / (1 + μ.real B)) (by positivity)
    have h3 : |∫ x in B, t x ∂μ - ∫ x in B, g x ∂μ| ≤ ε / (1 + μ.real B) * μ.real B := by
      rw [← integral_sub hint hg.integrableOn]
      have h4 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := B) (f := fun x => t x - g x)
        (C := ε / (1 + μ.real B)) hBfin (fun x _ => by rw [Real.norm_eq_abs]; exact hgt x)
      rwa [Real.norm_eq_abs] at h4
    have h5 := hgp B hB
    calc |∫ x in B, t x ∂μ - p B|
        ≤ |∫ x in B, t x ∂μ - ∫ x in B, g x ∂μ| + |∫ x in B, g x ∂μ - p B| := abs_sub_le _ _ _
      _ ≤ ε / (1 + μ.real B) * μ.real B + ε / (1 + μ.real B) :=
          add_le_add h3 (by rw [abs_sub_comm]; exact h5)
      _ = ε := by
          field_simp
          ring
  -- hence the two measures agree on measurable sets of finite `μ`-measure
  have hfin2 : ∀ B, MeasurableSet B → μ B < ∞ →
      ν B = μ.withDensity (fun x => ENNReal.ofReal (t x)) B := by
    intro B hB hBfin
    obtain ⟨hint, hval⟩ := hfin B hB hBfin
    rw [hν B hB, withDensity_apply _ hB, ← hval,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall ht0)]
  -- and `μ` is `σ`-finite
  rw [Measure.ext_iff_of_iUnion_eq_univ (iUnion_spanningSets μ)]
  intro i
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact hfin2 _ (hB.inter (measurableSet_spanningSets μ i))
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top μ i))

/-! ### Truncated Born sums of the effects -/

/-- For a finite set `F` of Fock indices, the truncated Born sum of the effect `P(B)` against any array `X` is the
integral over `B` of the truncated overlaps `(2π)⁻ⁿ ∑_{i,j ∈ F} ρ(ξ,V)_{ij} X_{ji}`. -/
private lemma trunc_born {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (heff : ∀ B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet B → ∀ u v : Occupation (Fin n),
      P.effect B u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ in B, (seed ξ).coefficients u v)
    (hint : ∀ u v : Occupation (Fin n), Integrable (fun ξ => (seed ξ).coefficients u v) volume)
    (X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (hB : MeasurableSet B)
    (F : Finset (Occupation (Fin n))) :
    Integrable (fun ξ => 1 / (2 * Real.pi) ^ n *
      (∑ i ∈ F, ∑ j ∈ F, (seed ξ).coefficients i j * X j i).re) volume ∧
    (∑ i ∈ F, ∑ j ∈ F, P.effect B i j * X j i).re =
      ∫ ξ in B, 1 / (2 * Real.pi) ^ n * (∑ i ∈ F, ∑ j ∈ F, (seed ξ).coefficients i j * X j i).re := by
  have hS : Integrable (fun ξ => ∑ i ∈ F, ∑ j ∈ F, (seed ξ).coefficients i j * X j i) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).mul_const _
  refine ⟨hS.re.const_mul _, ?_⟩
  have h1 : ∑ i ∈ F, ∑ j ∈ F, P.effect B i j * X j i =
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ in B, ∑ i ∈ F, ∑ j ∈ F, (seed ξ).coefficients i j * X j i := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      ((hint i j).mul_const _).integrableOn), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => ((hint i j).mul_const _).integrableOn), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, heff B hB i j, mul_assoc]
  rw [h1, Complex.re_ofReal_mul, integral_const_mul]
  congr 1
  exact (integral_re hS.integrableOn).symm

/-! ### The statement -/

theorem physical_born {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (hseed : ∀ ξ, IsGaussianState (seed ξ) (WithLp.ofLp ξ) V)
    (heff : ∀ B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet B → ∀ u v : Occupation (Fin n),
      P.effect B u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ in B, (seed ξ).coefficients u v)
    (ρ : State (Occupation (Fin n))) :
    P.law ρ.coefficients =
      (volume : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))).withDensity (fun ξ =>
        ENNReal.ofReal (1 / (2 * Real.pi) ^ n *
          (∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n),
            (seed ξ).coefficients u v * ρ.coefficients v u).re)) := by
  have hcpos : (0 : ℝ) < 1 / (2 * Real.pi) ^ n := by positivity
  have hint := entry_integrable P V seed hseed heff
  obtain ⟨hb1, -, hb3⟩ := born_truncation ρ.coefficients ρ.density
  refine measure_eq_withDensity_of_uniform volume (P.law ρ.coefficients)
    (fun ξ => 1 / (2 * Real.pi) ^ n *
      (∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n),
        (seed ξ).coefficients u v * ρ.coefficients v u).re)
    (fun ξ => mul_nonneg hcpos.le (hb3 _ (dens_effB (seed ξ).density)).2)
    (fun B => (∑' i : Occupation (Fin n), ∑' j : Occupation (Fin n),
      P.effect B i j * ρ.coefficients j i).re)
    (fun B hB => P.law_born ρ.coefficients ρ.density B hB) ?_
  intro η hη
  have hc1 : (0 : ℝ) < 1 / (2 * Real.pi) ^ n + 1 := by linarith
  obtain ⟨F₀, hF₀⟩ := hb1 (η / (1 / (2 * Real.pi) ^ n + 1)) (div_pos hη hc1)
  have hη' : η / (1 / (2 * Real.pi) ^ n + 1) ≤ η := div_le_self hη.le (by linarith)
  have hcη : 1 / (2 * Real.pi) ^ n * (η / (1 / (2 * Real.pi) ^ n + 1)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hc1]
    nlinarith
  refine ⟨fun ξ => 1 / (2 * Real.pi) ^ n *
      (∑ i ∈ F₀, ∑ j ∈ F₀, (seed ξ).coefficients i j * ρ.coefficients j i).re,
    (trunc_born P seed heff hint ρ.coefficients Set.univ MeasurableSet.univ F₀).1,
    fun ξ => ?_, fun B hB => ?_⟩
  · have h1 := hF₀ F₀ subset_rfl _ (dens_effB (seed ξ).density)
    rw [← mul_sub, abs_mul, abs_of_pos hcpos, ← Complex.sub_re]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h1) hcpos.le).trans hcη
  · have h1 := hF₀ F₀ subset_rfl _ (P.effect_form B hB)
    rw [← (trunc_born P seed heff hint ρ.coefficients B hB F₀).2, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h1.trans hη')


end
end GaussianSeedBorn

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt)
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open scoped ENNReal
namespace AgnGaussTomo
noncomputable section
private abbrev G (n : ℕ) := Fin n ⊕ Fin n

private lemma append_uniform {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y] [DecidableEq I]
    (P : FockPOVM I X) (e : X ≃ᵐ Y) :
    ∃ Q : FockPOVM I (Y × ℝ), ∀ ρ : State I,
      (∀ (B : Set Y) (H : Set ℝ), MeasurableSet B → MeasurableSet H →
        Q.law ρ.coefficients (B ×ˢ H) = volume (H ∩ Set.Icc 0 1) * P.law ρ.coefficients (e ⁻¹' B)) ∧
      (Q.law ρ.coefficients).map (fun y => e.symm y.1) = P.law ρ.coefficients := by
  let U := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure U := ⟨by simp [U,Real.volume_Icc]⟩
  let K := (Kernel.deterministic e e.measurable).prod (Kernel.const X U)
  have hK : IsMarkovKernel K := by dsimp [K]; infer_instance
  obtain ⟨Q,hQ⟩ := fockPOVM_postprocess P K hK
  refine ⟨Q,fun ρ => ?_⟩
  have rect (B : Set Y) (H : Set ℝ) (hb : MeasurableSet B) (hh : MeasurableSet H) :
      Q.law ρ.coefficients (B ×ˢ H) = volume (H ∩ Set.Icc 0 1) * P.law ρ.coefficients (e ⁻¹' B) := by
    rw [hQ, Measure.bind_apply (hb.prod hh) K.measurable.aemeasurable]
    have h (x : X) : K x (B ×ˢ H) = (e ⁻¹' B).indicator (fun _ => U H) x := by
      simp only [K,Kernel.prod_apply_prod,Kernel.deterministic_apply' e.measurable x hb, Kernel.const_apply]
      by_cases hx : e x ∈ B <;> simp [hx,Set.indicator,Set.mem_preimage]
    simp_rw [h]
    rw [lintegral_indicator_const (e.measurable hb), Measure.restrict_apply hh]
  refine ⟨rect,?_⟩
  ext A hA
  have hm : Measurable (fun y : Y × ℝ => e.symm y.1) := e.symm.measurable.comp measurable_fst
  rw [Measure.map_apply hm hA]
  have eqpre : (fun y : Y × ℝ => e.symm y.1) ⁻¹' A = ((e.symm ⁻¹' A) ×ˢ Set.univ) := by
    ext y; simp
  rw [eqpre]
  rw [rect _ _ (e.symm.measurable hA) MeasurableSet.univ]
  simp [Real.volume_Icc, Set.preimage_preimage]

/-- A centered pure seed yields both the Euclidean Gaussian POVM and the mission's
explicit displaced-seed POVM, with identical physical marginals on every input state. -/
theorem _root_.solution {n : ℕ} (τ : State (Occupation (Fin n)))
    (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hτ : IsGaussianState τ 0 W) (hp : IsPure τ) :
    ∃ (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
      (Q : FockPOVM (Occupation (Fin n)) ((Fin n ⊕ Fin n → ℝ) × ℝ)),
      IsGaussianMeasurement P W ∧ IsGaussianPOVM Q ∧ ∀ ρ : State (Occupation (Fin n)),
        (Q.law ρ.coefficients).map (fun p => WithLp.toLp 2 p.1) = P.law ρ.coefficients := by
  obtain ⟨P,R,hgauss,heff,hdisp⟩ := GaussianSeedPOVM.displaced_resolution τ W hτ hp
  let e := (MeasurableEquiv.toLp 2 (G n → ℝ)).symm
  obtain ⟨Q,hQ⟩ := append_uniform P e
  refine ⟨P,Q,⟨R,hgauss,heff⟩,?_,fun σ => (hQ σ).2⟩
  refine ⟨τ,_,hτ,?_⟩
  intro ρ hd B H hb hh
  let σ : State (Occupation (Fin n)) := ⟨ρ,hd⟩
  rw [(hQ σ).1 B H hb hh,GaussianSeedBorn.physical_born P W R hgauss heff σ,
    withDensity_apply _ (e.measurable hb)]
  congr 1
  let F (y : G n → ℝ) := ENNReal.ofReal (((2*Real.pi)^n)⁻¹ *
    (∑' i, ∑' j, (∑' a, ∑' b, dispOp y i a * τ.coefficients a b * star (dispOp y j b)) * ρ j i).re)
  change (∫⁻ x in e ⁻¹' B, ENNReal.ofReal (1 / (2 * Real.pi) ^ n *
    (∑' i, ∑' j, (R x).coefficients i j * ρ j i).re)) = ∫⁻ y in B, F y
  simp_rw [hdisp, one_div]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).setLIntegral_comp_preimage_emb e.measurableEmbedding F B

end
end AgnGaussTomo
