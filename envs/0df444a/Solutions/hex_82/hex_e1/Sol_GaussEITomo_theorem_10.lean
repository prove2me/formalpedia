-- Prove2me | solution 1 for GaussEITomo.theorem_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:58:39.341912+00:00
-- url     : https://prove2.me/submissions/391a764c-af82-43b0-98ca-c43c0f86fb9f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Theorems.hex_da.hex_9f.Thm_BosonicLearn_husimi_fourier
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_ff.hex_3c.Thm_BosonicResources_gaussian_covariance_uncertainty
import Theorems.hex_b2.hex_04.Thm_GaussEITomo_lemma_9
import Theorems.hex_58.hex_32.Thm_GaussEITomo_lemma_16
import Theorems.hex_dc.hex_ad.Thm_GaussEITomo_theorem_8
import Theorems.hex_e3.hex_18.Thm_BosonicLearn_traceDist_le_one
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature
  oscillatorTensor oscillatorCharacteristic oscillatorWeylKernel
  OscillatorCharacteristicSummable OscillatorKernel GaussianAt OscillatorCovariance
  varianceForm meanForm)
open GaussEITomo

namespace W70

lemma summ_norm {A : Type} [Fintype A] (ρ : OscillatorKernel A)
    (hρ : OscillatorCharacteristicSummable ρ) (ξ : InterleavedQuadrature A → ℝ) (u : Occupation A) :
    Summable (fun v => ‖ρ u v * oscillatorWeylKernel ξ v u‖) := by
  have h := (hρ ξ).1 u
  exact summable_norm_iff.mpr h

lemma summ_norm2 {A : Type} [Fintype A] (ρ : OscillatorKernel A)
    (hρ : OscillatorCharacteristicSummable ρ) (ξ : InterleavedQuadrature A → ℝ) :
    Summable (fun u => ‖∑' v, ρ u v * oscillatorWeylKernel ξ v u‖) := by
  have h := (hρ ξ).2
  exact summable_norm_iff.mpr h

/-- The Weyl kernel of `A ⊕ B` modes factorizes. -/
lemma weyl_sum {A B : Type} [Fintype A] [Fintype B] (η : InterleavedQuadrature (A ⊕ B) → ℝ)
    (v u : Occupation (A ⊕ B)) :
    oscillatorWeylKernel η v u =
      oscillatorWeylKernel (fun a : InterleavedQuadrature A => η (Sum.inl a.1, a.2))
          (v ∘ Sum.inl) (u ∘ Sum.inl) *
        oscillatorWeylKernel (fun b : InterleavedQuadrature B => η (Sum.inr b.1, b.2))
          (v ∘ Sum.inr) (u ∘ Sum.inr) := by
  simp only [oscillatorWeylKernel, Fintype.prod_sum_type, Function.comp]

lemma inner_tensor {A B : Type} [Fintype A] [Fintype B] (ρ : OscillatorKernel A)
    (σ : OscillatorKernel B)
    (hρ : OscillatorCharacteristicSummable ρ) (hσ : OscillatorCharacteristicSummable σ)
    (η : InterleavedQuadrature (A ⊕ B) → ℝ) (u : Occupation (A ⊕ B)) :
    ∑' v, oscillatorTensor ρ σ u v * oscillatorWeylKernel η v u =
        (∑' v1, ρ (u ∘ Sum.inl) v1 *
          oscillatorWeylKernel (fun a : InterleavedQuadrature A => η (Sum.inl a.1, a.2))
            v1 (u ∘ Sum.inl)) *
          (∑' v2, σ (u ∘ Sum.inr) v2 *
            oscillatorWeylKernel (fun b : InterleavedQuadrature B => η (Sum.inr b.1, b.2))
              v2 (u ∘ Sum.inr)) := by
  rw [tsum_mul_tsum_of_summable_norm (summ_norm ρ hρ _ _) (summ_norm σ hσ _ _)]
  rw [← (Equiv.sumArrowEquivProdArrow A B ℕ).tsum_eq]
  congr 1
  funext v
  simp only [oscillatorTensor, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
  rw [weyl_sum η v u]
  ring

/-- Characteristic function of a tensor product. -/
lemma char_tensor {A B : Type} [Fintype A] [Fintype B] (ρ : OscillatorKernel A)
    (σ : OscillatorKernel B)
    (hρ : OscillatorCharacteristicSummable ρ) (hσ : OscillatorCharacteristicSummable σ)
    (η : InterleavedQuadrature (A ⊕ B) → ℝ) :
    oscillatorCharacteristic (oscillatorTensor ρ σ) η =
      oscillatorCharacteristic ρ (fun a => η (Sum.inl a.1, a.2)) *
        oscillatorCharacteristic σ (fun b => η (Sum.inr b.1, b.2)) := by
  unfold oscillatorCharacteristic
  simp_rw [inner_tensor ρ σ hρ hσ η]
  rw [tsum_mul_tsum_of_summable_norm (summ_norm2 ρ hρ _) (summ_norm2 σ hσ _)]
  rw [← (Equiv.sumArrowEquivProdArrow A B ℕ).tsum_eq]
  rfl

/-! ### Beam splitter acting on the homodyne vector -/

lemma bs_ll {n : ℕ} (i j : Fin n) (a b : Fin 2) :
    beamSplitter n (Sum.inl i, a) (Sum.inl j, b) = if a = b ∧ i = j then 1 / Real.sqrt 2 else 0 := by
  unfold beamSplitter
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma bs_lr {n : ℕ} (i j : Fin n) (a b : Fin 2) :
    beamSplitter n (Sum.inl i, a) (Sum.inr j, b) = if a = b ∧ i = j then 1 / Real.sqrt 2 else 0 := by
  unfold beamSplitter
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma bs_rl {n : ℕ} (i j : Fin n) (a b : Fin 2) :
    beamSplitter n (Sum.inr i, a) (Sum.inl j, b) = if a = b ∧ i = j then 1 / Real.sqrt 2 else 0 := by
  unfold beamSplitter
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma bs_rr {n : ℕ} (i j : Fin n) (a b : Fin 2) :
    beamSplitter n (Sum.inr i, a) (Sum.inr j, b) = if a = b ∧ i = j then -1 / Real.sqrt 2 else 0 := by
  unfold beamSplitter
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma embed_l {n : ℕ} (ζ : InterleavedQuadrature (Fin n) → ℝ) (x : Fin n) (y : Fin 2) :
    embedXP ζ (Sum.inl x, y) = if y = 0 then ζ (x, 0) else 0 := rfl

lemma embed_r {n : ℕ} (ζ : InterleavedQuadrature (Fin n) → ℝ) (x : Fin n) (y : Fin 2) :
    embedXP ζ (Sum.inr x, y) = if y = 1 then ζ (x, 1) else 0 := rfl

lemma bs_inl {n : ℕ} (ζ : InterleavedQuadrature (Fin n) → ℝ) (i : Fin n) (c : Fin 2) :
    ((beamSplitter n).transpose.mulVec (embedXP ζ)) (Sum.inl i, c) = ζ (i, c) / Real.sqrt 2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, bs_ll, bs_rl, embed_l, embed_r]
  fin_cases c <;> simp [ite_and, Finset.sum_ite_eq'] <;> ring

lemma bs_inr {n : ℕ} (ζ : InterleavedQuadrature (Fin n) → ℝ) (i : Fin n) (c : Fin 2) :
    ((beamSplitter n).transpose.mulVec (embedXP ζ)) (Sum.inr i, c) =
      (if c = 0 then ζ (i, 0) else -ζ (i, 1)) / Real.sqrt 2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, bs_lr, bs_rr, embed_l, embed_r]
  fin_cases c <;> simp [ite_and, Finset.sum_ite_eq'] <;> ring

/-- The sign vector of `zflip`. -/
lemma zflip_mulVec {n : ℕ} (x : InterleavedQuadrature (Fin n) → ℝ) (a : InterleavedQuadrature (Fin n)) :
    ((zflip (Fin n)).mulVec x) a = (if a.2 = 0 then 1 else -1) * x a := by
  simp [zflip, Matrix.mulVec_diagonal]

/-! ### Characteristic functions of measures on `ι → ℝ` -/

lemma cont_char {ι : Type} [Fintype ι] (x : ι → ℝ) :
    Continuous (fun y : ι → ℝ => Complex.exp (Complex.I * ((∑ a, x a * y a : ℝ) : ℂ))) := by
  fun_prop

/-- Characteristic function of a measure on `ι → ℝ`. -/
noncomputable def pcf {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) (x : ι → ℝ) : ℂ :=
  ∫ y, Complex.exp (Complex.I * ((∑ a, x a * y a : ℝ) : ℂ)) ∂ν

/-- The scaled homodyne outcome of the beam-splitter scheme has characteristic function
`χ_{ρ₁}(x) χ_{ρ₂}(Zx)`. -/
lemma homodyne_core {n : ℕ} (ρ₁ ρ₂ : OscillatorKernel (Fin n))
    (hs₁ : OscillatorCharacteristicSummable ρ₁) (hs₂ : OscillatorCharacteristicSummable ρ₂)
    (τ : OscillatorKernel (Fin n ⊕ Fin n))
    (hτ : IsGaussianUnitaryImage (beamSplitter n) (oscillatorTensor ρ₁ ρ₂) τ)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ μ)
    (x : InterleavedQuadrature (Fin n) → ℝ) :
    pcf (μ.map (fun y => Real.sqrt 2 • y)) x =
      oscillatorCharacteristic ρ₁ x * oscillatorCharacteristic ρ₂ ((zflip (Fin n)).mulVec x) := by
  unfold pcf
  rw [integral_map (by fun_prop) (cont_char x).aestronglyMeasurable]
  have h1 : ∀ y : InterleavedQuadrature (Fin n) → ℝ,
      (∑ a, x a * (Real.sqrt 2 • y) a) = ∑ a, (Real.sqrt 2 • x) a * y a := by
    intro y
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1]
  rw [hμ.2, hτ, char_tensor _ _ hs₁ hs₂]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  congr 1
  · congr 1
    funext a
    rw [bs_inl]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  · congr 1
    funext a
    rw [bs_inr, zflip_mulVec]
    obtain ⟨i, c⟩ := a
    fin_cases c <;> simp [Pi.smul_apply, smul_eq_mul] <;> field_simp

lemma pcf_map_toLp {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) (t : EuclideanSpace ℝ ι) :
    charFun (ν.map (WithLp.toLp 2)) t = pcf ν (WithLp.ofLp t) := by
  have hc : Continuous fun x : EuclideanSpace ℝ ι => Complex.exp ((inner ℝ x t : ℝ) * Complex.I) := by
    fun_prop
  rw [charFun_apply, integral_map (by fun_prop) hc.aestronglyMeasurable]
  unfold pcf
  congr 1
  funext y
  congr 1
  simp [PiLp.inner_apply, mul_comm]

lemma pcf_ext {ι : Type} [Fintype ι] (ν₁ ν₂ : Measure (ι → ℝ)) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (h : ∀ x, pcf ν₁ x = pcf ν₂ x) : ν₁ = ν₂ := by
  have key : ν₁.map (WithLp.toLp 2) = ν₂.map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun
    funext t
    rw [pcf_map_toLp, pcf_map_toLp, h]
  have e : ∀ ν : Measure (ι → ℝ), (ν.map (WithLp.toLp 2)).map WithLp.ofLp = ν := by
    intro ν
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → (ι → ℝ)) = id := by
      funext y
      rfl
    rw [this, Measure.map_id]
  rw [← e ν₁, ← e ν₂, key]

lemma pcf_gaussLaw {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ℝ) (C : Matrix ι ι ℝ)
    (hC : C.PosSemidef) (x : ι → ℝ) :
    pcf (gaussLaw M C) x = Complex.exp (Complex.I * ((∑ a, x a * M a : ℝ) : ℂ) -
      ((∑ a, ∑ b, x a * C a b * x b : ℝ) : ℂ) / 2) := by
  unfold pcf gaussLaw
  rw [integral_map (by fun_prop) (cont_char x).aestronglyMeasurable]
  have := ProbabilityTheory.charFun_multivariateGaussian (μ := WithLp.toLp 2 M) hC (WithLp.toLp 2 x)
  rw [charFun_apply] at this
  convert this using 2
  · funext z
    congr 1
    simp [PiLp.inner_apply, mul_comm]
  · simp [PiLp.inner_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm,
      mul_assoc]

lemma norm_pcf_le {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (x : ι → ℝ) : ‖pcf ν x‖ ≤ 1 := by
  unfold pcf
  have h : ∀ᵐ y ∂ν, ‖Complex.exp (Complex.I * ((∑ a, x a * y a : ℝ) : ℂ))‖ ≤ 1 := by
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Complex.norm_exp]
    simp
  calc ‖∫ y, Complex.exp (Complex.I * ((∑ a, x a * y a : ℝ) : ℂ)) ∂ν‖ ≤ 1 * ν.real Set.univ :=
        norm_integral_le_of_norm_le_const h
    _ = 1 := by simp

lemma psd_of_pcf {ι : Type} [Fintype ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (M : ι → ℝ) (C : Matrix ι ι ℝ) (hCs : C.transpose = C)
    (h : ∀ x, pcf ν x = Complex.exp (Complex.I * ((∑ a, x a * M a : ℝ) : ℂ) -
      ((∑ a, ∑ b, x a * C a b * x b : ℝ) : ℂ) / 2)) : C.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · show Matrix.conjTranspose C = C
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hCs
  · intro x
    have hle := norm_pcf_le ν x
    rw [h x, Complex.norm_exp] at hle
    have hre : (Complex.I * ((∑ a, x a * M a : ℝ) : ℂ) -
        ((∑ a, ∑ b, x a * C a b * x b : ℝ) : ℂ) / 2).re = -(∑ a, ∑ b, x a * C a b * x b) / 2 := by
      simp [Complex.sub_re, Complex.mul_re, Complex.div_re]
      ring
    rw [hre, Real.exp_le_one_iff] at hle
    have h0 : 0 ≤ ∑ a, ∑ b, x a * C a b * x b := by linarith
    have e : dotProduct (star x) (C.mulVec x) = ∑ a, ∑ b, x a * C a b * x b := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    rw [e]
    exact h0

lemma zflip_conj {n : ℕ} (V : OscillatorCovariance (Fin n)) (a b : InterleavedQuadrature (Fin n)) :
    (zflip (Fin n) * V * zflip (Fin n)) a b =
      (if a.2 = 0 then 1 else -1) * V a b * (if b.2 = 0 then 1 else -1) := by
  simp [zflip, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Lemma 5, from the characteristic functions of the two input states. -/
theorem lemma5_main {n : ℕ} (ρ₁ ρ₂ : OscillatorKernel (Fin n))
    (m₁ m₂ : InterleavedQuadrature (Fin n) → ℝ) (V₁ V₂ : OscillatorCovariance (Fin n))
    (hs₁ : OscillatorCharacteristicSummable ρ₁) (hs₂ : OscillatorCharacteristicSummable ρ₂)
    (hV₁ : V₁.transpose = V₁) (hV₂ : V₂.transpose = V₂)
    (hc₁ : ∀ ξ, oscillatorCharacteristic ρ₁ ξ =
      Complex.exp (((-varianceForm V₁ ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm m₁ ξ : ℂ)))
    (hc₂ : ∀ ξ, oscillatorCharacteristic ρ₂ ξ =
      Complex.exp (((-varianceForm V₂ ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm m₂ ξ : ℂ)))
    (τ : OscillatorKernel (Fin n ⊕ Fin n))
    (hτ : IsGaussianUnitaryImage (beamSplitter n) (oscillatorTensor ρ₁ ρ₂) τ)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ μ) :
    μ.map (fun y => Real.sqrt 2 • y) =
      gaussLaw (m₁ + (zflip (Fin n)).mulVec m₂)
        ((1 / 2 : ℝ) • (V₁ + zflip (Fin n) * V₂ * zflip (Fin n))) := by
  set C : OscillatorCovariance (Fin n) := (1 / 2 : ℝ) • (V₁ + zflip (Fin n) * V₂ * zflip (Fin n))
    with hCdef
  set M : InterleavedQuadrature (Fin n) → ℝ := m₁ + (zflip (Fin n)).mulVec m₂ with hMdef
  have : IsProbabilityMeasure μ := hμ.1
  have hprob : IsProbabilityMeasure (μ.map (fun y => Real.sqrt 2 • y)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hCe : ∀ a b, C a b = (1 / 2) * (V₁ a b +
      (if a.2 = 0 then 1 else -1) * V₂ a b * (if b.2 = 0 then 1 else -1)) := by
    intro a b
    rw [hCdef, Matrix.smul_apply, Matrix.add_apply, zflip_conj, smul_eq_mul]
  have hform : ∀ x, pcf (μ.map (fun y => Real.sqrt 2 • y)) x =
      Complex.exp (Complex.I * ((∑ a, x a * M a : ℝ) : ℂ) -
        ((∑ a, ∑ b, x a * C a b * x b : ℝ) : ℂ) / 2) := by
    intro x
    rw [homodyne_core ρ₁ ρ₂ hs₁ hs₂ τ hτ μ hμ x, hc₁, hc₂, ← Complex.exp_add]
    have e1 : (∑ a, x a * M a) = meanForm m₁ x + meanForm m₂ ((zflip (Fin n)).mulVec x) := by
      simp only [hMdef, meanForm, Pi.add_apply, zflip_mulVec, mul_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    have e2 : (∑ a, ∑ b, x a * C a b * x b) =
        (varianceForm V₁ x + varianceForm V₂ ((zflip (Fin n)).mulVec x)) / 2 := by
      simp only [hCe, varianceForm, zflip_mulVec, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    rw [e1, e2]
    congr 1
    push_cast
    ring
  have hCs : C.transpose = C := by
    ext a b
    have h1 := congrFun (congrFun hV₁ a) b
    have h2 := congrFun (congrFun hV₂ a) b
    simp only [Matrix.transpose_apply] at h1 h2
    rw [Matrix.transpose_apply, hCe, hCe, h1, h2]
    ring
  have hC := psd_of_pcf _ M C hCs hform
  have : IsFiniteMeasure (gaussLaw M C) := by
    unfold gaussLaw
    infer_instance
  apply pcf_ext
  intro x
  rw [hform, pcf_gaussLaw M C hC]

/-! ### Transpose of a state -/

lemma disp_conj (z : ℂ) (m k : ℕ) :
    star (QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix z m k) =
      QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix (star z) m k := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.normSq_conj]
  congr 1
  simp only [map_sum, map_div₀, map_mul, map_pow, map_neg, Complex.conj_conj, map_natCast]

/-- `ξ ↦ (−ξ_x, ξ_p)`. -/
def refl {I : Type} (ξ : InterleavedQuadrature I → ℝ) : InterleavedQuadrature I → ℝ :=
  fun a => if a.2 = 0 then -ξ a else ξ a

lemma weyl_conj {I : Type} [Fintype I] (ξ : InterleavedQuadrature I → ℝ) (v u : Occupation I) :
    star (oscillatorWeylKernel ξ v u) = oscillatorWeylKernel (refl ξ) v u := by
  unfold oscillatorWeylKernel
  rw [star_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [disp_conj]
  congr 1
  simp only [refl]
  apply Complex.ext <;> simp [Complex.star_def, Complex.div_re, Complex.div_im]

lemma state_herm {I : Type} (ρ : State I) (u v : I) :
    ρ.coefficients v u = star (ρ.coefficients u v) := by
  classical
  have hX := ρ.density.2.1
  by_cases huv : u = v
  · subst huv
    have h := (hX {u} (fun _ => 1)).1
    simp at h
    apply Complex.ext <;> simp [h]
  · have h1 := (hX {u, v} (fun i => if i = u then 1 else if i = v then 1 else 0)).1
    have h2 := (hX {u, v} (fun i => if i = u then 1 else if i = v then Complex.I else 0)).1
    have h3 := (hX {u} (fun _ => 1)).1
    have h4 := (hX {v} (fun _ => 1)).1
    simp [Finset.sum_pair huv, huv, Ne.symm huv] at h1 h2 h3 h4
    apply Complex.ext <;> simp <;> linarith

lemma transpose_term {I : Type} [Fintype I] (ρ : State (Occupation I))
    (ξ : InterleavedQuadrature I → ℝ) (u v : Occupation I) :
    fockTranspose ρ.coefficients u v * oscillatorWeylKernel ξ v u =
      star (ρ.coefficients u v * oscillatorWeylKernel (refl ξ) v u) := by
  have hr : refl (refl ξ) = ξ := by
    funext a
    simp only [refl]
    split_ifs <;> ring
  rw [star_mul', weyl_conj, hr, fockTranspose, state_herm ρ u v]

lemma summ_transpose {I : Type} [Fintype I] (ρ : State (Occupation I))
    (hs : OscillatorCharacteristicSummable ρ.coefficients) :
    OscillatorCharacteristicSummable (fockTranspose ρ.coefficients) := by
  intro ξ
  have h := hs (refl ξ)
  constructor
  · intro u
    simp_rw [transpose_term ρ ξ u]
    exact (h.1 u).star
  · simp_rw [transpose_term ρ ξ, ← tsum_star]
    exact h.2.star

lemma char_transpose {I : Type} [Fintype I] (ρ : State (Occupation I))
    (ξ : InterleavedQuadrature I → ℝ) :
    oscillatorCharacteristic (fockTranspose ρ.coefficients) ξ =
      star (oscillatorCharacteristic ρ.coefficients (refl ξ)) := by
  unfold oscillatorCharacteristic
  simp_rw [transpose_term ρ ξ, ← tsum_star]

lemma char_transpose_gauss {n : ℕ} (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hc : ∀ ξ, oscillatorCharacteristic ρ.coefficients ξ =
      Complex.exp (((-varianceForm V ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm m ξ : ℂ)))
    (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    oscillatorCharacteristic (fockTranspose ρ.coefficients) ξ =
      Complex.exp (((-varianceForm (zflip (Fin n) * V * zflip (Fin n)) ξ / 4 : ℝ) : ℂ) +
        Complex.I * (meanForm ((zflip (Fin n)).mulVec m) ξ : ℂ)) := by
  rw [char_transpose, hc]
  have e1 : varianceForm V (refl ξ) = varianceForm (zflip (Fin n) * V * zflip (Fin n)) ξ := by
    simp only [varianceForm, zflip_conj, refl]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    split_ifs <;> ring
  have e2 : meanForm m (refl ξ) = -meanForm ((zflip (Fin n)).mulVec m) ξ := by
    simp only [meanForm, zflip_mulVec, refl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> ring
  rw [e1, e2, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-! ### The heterodyne law -/

/-- Grouped index of an interleaved quadrature. -/
def gidx {n : ℕ} (a : InterleavedQuadrature (Fin n)) : Fin n ⊕ Fin n :=
  if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1

lemma sum_gidx {n : ℕ} (f : Fin n ⊕ Fin n → ℝ) :
    ∑ a : InterleavedQuadrature (Fin n), f (gidx a) = ∑ b, f b := by
  simp [gidx, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_sum_type,
    Finset.sum_add_distrib]

/-- The grouped copy of an interleaved vector. -/
def grp {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun j => ξ (j, 0)) (fun j => ξ (j, 1))

lemma grp_gidx {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) (a : InterleavedQuadrature (Fin n)) :
    grp ξ (gidx a) = ξ a := by
  obtain ⟨j, c⟩ := a
  fin_cases c <;> rfl

lemma pcf_hetLaw {n : ℕ} (ρ : State (Occupation (Fin n))) (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    pcf (hetLaw ρ.coefficients) ξ =
      ((Real.exp (-(∑ a, ξ a ^ 2) / 4) : ℝ) : ℂ) * oscillatorCharacteristic ρ.coefficients ξ := by
  obtain ⟨_, hQ0, hQm, _, hF⟩ := BosonicLearn.husimi_fourier ρ
  have step1 : pcf (hetLaw ρ.coefficients) ξ =
      ∫ β : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        Complex.exp (Complex.I * ((∑ a, ξ a * WithLp.ofLp β (gidx a) : ℝ) : ℂ))
          ∂(BosonicLearn.heterodyneLaw ρ.coefficients) := by
    unfold pcf hetLaw
    rw [integral_map (by fun_prop) (cont_char ξ).aestronglyMeasurable]
    rfl
  have hfm : Measurable (fun β : EuclideanSpace ℝ (Fin n ⊕ Fin n) =>
      (BosonicLearn.husimiQ ρ.coefficients (WithLp.ofLp β)).toNNReal) :=
    (hQm.comp (WithLp.measurable_ofLp _ _)).real_toNNReal
  have step2 : ∫ β : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        Complex.exp (Complex.I * ((∑ a, ξ a * WithLp.ofLp β (gidx a) : ℝ) : ℂ))
          ∂(BosonicLearn.heterodyneLaw ρ.coefficients) =
      ∫ β : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        (BosonicLearn.husimiQ ρ.coefficients (WithLp.ofLp β)).toNNReal •
          Complex.exp (Complex.I * ((∑ a, ξ a * WithLp.ofLp β (gidx a) : ℝ) : ℂ)) := by
    unfold BosonicLearn.heterodyneLaw
    exact integral_withDensity_eq_integral_smul hfm _
  have step3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin n ⊕ Fin n)).integral_comp' (fun x : Fin n ⊕ Fin n → ℝ =>
      (BosonicLearn.husimiQ ρ.coefficients x).toNNReal •
        Complex.exp (Complex.I * ((∑ a, ξ a * x (gidx a) : ℝ) : ℂ)))
  have step4 : ∀ x : Fin n ⊕ Fin n → ℝ,
      (BosonicLearn.husimiQ ρ.coefficients x).toNNReal •
        Complex.exp (Complex.I * ((∑ a, ξ a * x (gidx a) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((∑ b, grp ξ b * x b : ℝ) : ℂ)) *
        ((BosonicLearn.husimiQ ρ.coefficients x : ℝ) : ℂ) := by
    intro x
    have hs : (∑ a, ξ a * x (gidx a)) = ∑ b, grp ξ b * x b := by
      rw [← sum_gidx (fun b => grp ξ b * x b)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [grp_gidx]
    rw [hs, NNReal.smul_def, Real.coe_toNNReal _ (hQ0 x), Complex.real_smul, mul_comm]
  have hint : (fun a : InterleavedQuadrature (Fin n) =>
      if a.2 = 0 then grp ξ (Sum.inl a.1) else grp ξ (Sum.inr a.1)) = ξ := by
    funext a
    obtain ⟨j, c⟩ := a
    fin_cases c <;> rfl
  have hsq : (∑ b, grp ξ b ^ 2) = ∑ a, ξ a ^ 2 := by
    rw [← sum_gidx (fun b => grp ξ b ^ 2)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [grp_gidx]
  rw [step1, step2]
  simp only [MeasurableEquiv.coe_toLp_symm] at step3
  rw [step3]
  simp_rw [step4]
  rw [hF (grp ξ), hint, hsq]

lemma hetLaw_finite {n : ℕ} (ρ : State (Occupation (Fin n))) :
    IsFiniteMeasure (hetLaw ρ.coefficients) := by
  obtain ⟨_, _, _, hQi, _⟩ := BosonicLearn.husimi_fourier ρ
  have hi : Integrable (fun β : EuclideanSpace ℝ (Fin n ⊕ Fin n) =>
      BosonicLearn.husimiQ ρ.coefficients (WithLp.ofLp β)) := by
    have := (PiLp.volume_preserving_ofLp (Fin n ⊕ Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n ⊕ Fin n → ℝ)).symm.measurableEmbedding
      (g := BosonicLearn.husimiQ ρ.coefficients)
    exact this.mpr hQi
  have : IsFiniteMeasure (BosonicLearn.heterodyneLaw ρ.coefficients) := by
    unfold BosonicLearn.heterodyneLaw
    exact isFiniteMeasure_withDensity_ofReal hi.2
  unfold hetLaw
  infer_instance

/-! ### Linear images -/

lemma sum_mulVec {ι : Type} [Fintype ι] (S : Matrix ι ι ℝ) (ξ y : ι → ℝ) :
    (∑ a, ξ a * S.mulVec y a) = ∑ b, S.transpose.mulVec ξ b * y b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma pcf_map_mulVec {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) (S : Matrix ι ι ℝ)
    (ξ : ι → ℝ) : pcf (ν.map (fun y => S.mulVec y)) ξ = pcf ν (S.transpose.mulVec ξ) := by
  unfold pcf
  rw [integral_map (Continuous.measurable (by fun_prop)).aemeasurable
    (cont_char ξ).aestronglyMeasurable]
  simp_rw [sum_mulVec]

lemma pcf_map_comp {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) (f : (ι → ℝ) → (ι → ℝ))
    (hf : Measurable f) (S : Matrix ι ι ℝ) (ξ : ι → ℝ) :
    pcf (ν.map (fun y => S.mulVec (f y))) ξ = pcf (ν.map f) (S.transpose.mulVec ξ) := by
  have hS : Measurable (fun y : ι → ℝ => S.mulVec y) := Continuous.measurable (by fun_prop)
  rw [show (fun y => S.mulVec (f y)) = (fun y => S.mulVec y) ∘ f from rfl,
    ← Measure.map_map hS hf, pcf_map_mulVec]

lemma vf_eq {I : Type} [Fintype I] (M : OscillatorCovariance I) (v : InterleavedQuadrature I → ℝ) :
    varianceForm M v = dotProduct v (M.mulVec v) := by
  simp only [varianceForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma quad_conj {ι : Type} [Fintype ι] (A M : Matrix ι ι ℝ) (ξ : ι → ℝ) :
    dotProduct (A.mulVec ξ) (M.mulVec (A.mulVec ξ)) =
      dotProduct ξ ((A.transpose * M * A).mulVec ξ) := by
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-! ### Symplectic matrices are invertible -/

lemma omega_sq (n : ℕ) : Omega (Fin n) * Omega (Fin n) = -1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Omega,
    Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp [hij, eq_comm]

lemma symp_mul_inv {n : ℕ} (S : OscillatorCovariance (Fin n)) (hS : IsSymplectic S) :
    S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 := by
  have h1 : S * (-(Omega (Fin n) * S.transpose * Omega (Fin n))) = 1 := by
    have : S * (Omega (Fin n) * S.transpose * Omega (Fin n)) = -1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have := hS
      unfold IsSymplectic at this
      rw [this, omega_sq]
    rw [Matrix.mul_neg, this, neg_neg]
  have hinv := Matrix.inv_eq_right_inv h1
  rw [hinv]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

lemma zflip_sq (n : ℕ) : zflip (Fin n) * zflip (Fin n) = 1 := by
  rw [zflip, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  split_ifs <;> norm_num

lemma zflip_t (n : ℕ) : (zflip (Fin n)).transpose = zflip (Fin n) := Matrix.diagonal_transpose _

/-- Proposition 15, for an arbitrary input state. -/
theorem prop15_main {n : ℕ} (ρ : State (Occupation (Fin n))) (S : OscillatorCovariance (Fin n))
    (hS : IsSymplectic S) (σ : State (Occupation (Fin n)))
    (hσ : ∀ ξ, oscillatorCharacteristic σ.coefficients ξ = Complex.exp
      (((-varianceForm (zflip (Fin n) * S⁻¹ * S⁻¹.transpose * zflip (Fin n)) ξ / 4 : ℝ) : ℂ) +
        Complex.I * (meanForm (0 : InterleavedQuadrature (Fin n) → ℝ) ξ : ℂ)))
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ.coefficients σ.coefficients) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ)
    (τS : State (Occupation (Fin n)))
    (hτS : IsGaussianUnitaryImage S ρ.coefficients τS.coefficients) :
    μ.map (fun y => S.mulVec (Real.sqrt 2 • y)) = hetLaw τS.coefficients := by
  have hsρ := (BosonicLearn.husimi_fourier ρ).1
  have hsσ := (BosonicLearn.husimi_fourier σ).1
  have : IsProbabilityMeasure μ := hμ.1
  have : IsFiniteMeasure (hetLaw τS.coefficients) := hetLaw_finite τS
  have hinv := symp_mul_inv S hS
  apply pcf_ext
  intro ξ
  rw [pcf_map_comp μ (fun y => Real.sqrt 2 • y) (by fun_prop) S ξ,
    homodyne_core ρ.coefficients σ.coefficients hsρ hsσ τ.coefficients hτ μ hμ, pcf_hetLaw, hτS,
    hσ]
  have hmf : meanForm (0 : InterleavedQuadrature (Fin n) → ℝ)
      ((zflip (Fin n)).mulVec (S.transpose.mulVec ξ)) = 0 := by
    simp [meanForm]
  have hM : (zflip (Fin n) * S.transpose).transpose *
      (zflip (Fin n) * S⁻¹ * S⁻¹.transpose * zflip (Fin n)) * (zflip (Fin n) * S.transpose) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, zflip_t]
    have hzz : ∀ X : OscillatorCovariance (Fin n), zflip (Fin n) * (zflip (Fin n) * X) = X := by
      intro X
      rw [← Matrix.mul_assoc, zflip_sq, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hzz]
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul, ← Matrix.transpose_mul, hinv.1,
      Matrix.transpose_one]
  have hvf : varianceForm (zflip (Fin n) * S⁻¹ * S⁻¹.transpose * zflip (Fin n))
      ((zflip (Fin n)).mulVec (S.transpose.mulVec ξ)) = ∑ a, ξ a ^ 2 := by
    rw [vf_eq, Matrix.mulVec_mulVec, quad_conj, hM, Matrix.one_mulVec]
    simp [dotProduct, sq]
  rw [hmf, hvf, Complex.ofReal_exp]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  ring_nf

/-! ### Vacuum and the Euler scheme -/

lemma normSq_alpha (x p : ℝ) :
    Complex.normSq ((-(p : ℂ) + Complex.I * (x : ℂ)) / (Real.sqrt 2 : ℂ)) = (x ^ 2 + p ^ 2) / 2 := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  simp [Complex.normSq_apply]
  ring

lemma char_vacuum (n : ℕ) (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    oscillatorCharacteristic (AgnGaussTomo.vacuum n) ξ =
      ((Real.exp (-(∑ a, ξ a ^ 2) / 4) : ℝ) : ℂ) := by
  have h1 : ∀ u : Occupation (Fin n),
      ∑' v, AgnGaussTomo.vacuum n u v * oscillatorWeylKernel ξ v u =
        if u = 0 then oscillatorWeylKernel ξ 0 0 else 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [tsum_eq_single 0]
      · simp [AgnGaussTomo.vacuum]
      · intro b hb
        simp [AgnGaussTomo.vacuum, hb]
    · simp [AgnGaussTomo.vacuum, hu]
  unfold oscillatorCharacteristic
  simp_rw [h1]
  rw [tsum_ite_eq]
  unfold oscillatorWeylKernel
  simp only [QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix, Pi.zero_apply,
    Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one, min_self, zero_add,
    Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, div_one, normSq_alpha]
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [Fintype.sum_prod_type, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp only [Fin.sum_univ_two]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- The Euler-decomposition passive scheme, for an arbitrary input state. -/
theorem euler_main {n : ℕ} (ρ : State (Occupation (Fin n)))
    (O₁ O₂ : OscillatorCovariance (Fin n)) (hO₁ : IsSymplecticOrthogonal O₁)
    (z : Fin n → ℝ) (hz : ∀ j, 0 < z j)
    (σ : State (Occupation (Fin n)))
    (hσ : IsGaussianUnitaryImage (squeezeDiag z)⁻¹ (AgnGaussTomo.vacuum n) σ.coefficients)
    (ρ' : State (Occupation (Fin n)))
    (hρ' : IsGaussianUnitaryImage O₂ ρ.coefficients ρ'.coefficients)
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ'.coefficients σ.coefficients) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ)
    (τS : State (Occupation (Fin n)))
    (hτS : IsGaussianUnitaryImage (O₁ * squeezeDiag z * O₂) ρ.coefficients τS.coefficients) :
    μ.map (fun y => O₁.mulVec ((squeezeDiag z).mulVec (Real.sqrt 2 • y))) =
      hetLaw τS.coefficients := by
  have hsρ' := (BosonicLearn.husimi_fourier ρ').1
  have hsσ := (BosonicLearn.husimi_fourier σ).1
  have : IsProbabilityMeasure μ := hμ.1
  have : IsFiniteMeasure (hetLaw τS.coefficients) := hetLaw_finite τS
  -- facts about the diagonal squeezing matrix
  have hd : ∀ a : InterleavedQuadrature (Fin n),
      (if a.2 = 0 then z a.1 else (z a.1)⁻¹) ≠ 0 := by
    intro a
    have := hz a.1
    split_ifs
    · exact ne_of_gt this
    · exact inv_ne_zero (ne_of_gt this)
  have hdet : IsUnit (squeezeDiag z).det := by
    unfold squeezeDiag
    rw [Matrix.det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr (fun a _ => hd a))
  have hZt : (squeezeDiag z).transpose = squeezeDiag z := Matrix.diagonal_transpose _
  have hZit : ((squeezeDiag z)⁻¹).transpose = (squeezeDiag z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hZt]
  have hcomm : squeezeDiag z * zflip (Fin n) = zflip (Fin n) * squeezeDiag z := by
    unfold squeezeDiag zflip
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    ring
  have hconj : (squeezeDiag z)⁻¹ * zflip (Fin n) * squeezeDiag z = zflip (Fin n) := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]
  have hfun : (fun y => O₁.mulVec ((squeezeDiag z).mulVec (Real.sqrt 2 • y))) =
      fun y => (O₁ * squeezeDiag z).mulVec (Real.sqrt 2 • y) := by
    funext y
    rw [Matrix.mulVec_mulVec]
  rw [hfun]
  apply pcf_ext
  intro ξ
  rw [pcf_map_comp μ (fun y => Real.sqrt 2 • y) (by fun_prop) (O₁ * squeezeDiag z) ξ,
    homodyne_core ρ'.coefficients σ.coefficients hsρ' hsσ τ.coefficients hτ μ hμ, pcf_hetLaw, hτS,
    hρ', hσ, char_vacuum]
  have harg : O₂.transpose.mulVec ((O₁ * squeezeDiag z).transpose.mulVec ξ) =
      (O₁ * squeezeDiag z * O₂).transpose.mulVec ξ := by
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul (O₁ * squeezeDiag z) O₂]
  have hM : ((squeezeDiag z)⁻¹).transpose * zflip (Fin n) * (O₁ * squeezeDiag z).transpose =
      zflip (Fin n) * O₁.transpose := by
    rw [hZit, Matrix.transpose_mul, hZt, ← Matrix.mul_assoc, hconj]
  have hMM : (zflip (Fin n) * O₁.transpose).transpose * 1 * (zflip (Fin n) * O₁.transpose) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, zflip_t, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (zflip (Fin n)), zflip_sq, Matrix.one_mul, hO₁.2]
  have hnorm : (∑ a, ((((squeezeDiag z)⁻¹).transpose.mulVec
      ((zflip (Fin n)).mulVec ((O₁ * squeezeDiag z).transpose.mulVec ξ))) a) ^ 2) =
      ∑ a, ξ a ^ 2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]
    have := quad_conj (zflip (Fin n) * O₁.transpose) 1 ξ
    rw [Matrix.one_mulVec, hMM, Matrix.one_mulVec] at this
    simpa [dotProduct, sq] using this
  rw [harg, hnorm]
  ring

end W70

section L12sec

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace W70L

noncomputable section

section helpers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Write a positive covariance and its inverse in the same orthonormal eigenbasis. -/
theorem inverse_coordinates (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ (e : Matrix ι ι ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ) (a : ι → ℝ),
      (∀ i, 0 < a i) ∧ e A = diagonal a ∧ e A⁻¹ = diagonal (fun i => (a i)⁻¹) ∧
      (∀ X, AgnGaussTomo.opNorm (e X) = AgnGaussTomo.opNorm X) ∧
      (∀ X, (e X).PosSemidef ↔ X.PosSemidef) := by
  let u := hA.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star u)
  let a := hA.isHermitian.eigenvalues
  have ha (i) : 0 < a i := hA.eigenvalues_pos i
  have hdiag : e A = diagonal a := by
    simpa [e,u,a] using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨e, a, ha, hdiag, ?_, ?_, ?_⟩
  · have hL : e A * e A⁻¹ = 1 := by
      rw [← map_mul, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), map_one]
    have hR : e A * diagonal (fun i => (a i)⁻¹) = 1 := by
      rw [hdiag, diagonal_mul_diagonal]; simp [(ha _).ne']
    exact Matrix.right_inv_eq_right_inv hL hR
  · intro X
    change ‖e X‖ = ‖X‖
    simp only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  · intro X
    rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef]
    exact ⟨fun h => by simpa using map_nonneg e.symm h, fun h => map_nonneg e h⟩

/-- A positive covariance dominates the identity after scaling by the inverse norm. -/
theorem identity_le_invNorm_smul (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    1 ≤ AgnGaussTomo.opNorm A⁻¹ • A := by
  obtain ⟨e,a,ha,hA',hi,hn,hp⟩ := inverse_coordinates A hA
  apply le_iff.mpr
  apply (hp _).mp
  rw [map_sub, map_smul, map_one, hA']
  have hnorm : AgnGaussTomo.opNorm A⁻¹ = ‖fun i => (a i)⁻¹‖ := by
    rw [← hn A⁻¹, hi]; exact l2_opNorm_diagonal _
  rw [← diagonal_one (n := ι), ← diagonal_smul, diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  have h := norm_le_pi_norm (fun j => (a j)⁻¹) i
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha _)), ← hnorm] at h
  simpa [Pi.smul_apply, smul_eq_mul] using
    (sub_nonneg.mpr ((inv_le_iff_one_le_mul₀ (ha i)).mp h))

/-- The Loewner comparison with its inverse gives a square-root bound on the norm. -/
theorem invNorm_le_sqrt (A : Matrix ι ι ℝ) (hA : A.PosDef) (c : ℝ)
    (h : A⁻¹ ≤ c • A) : AgnGaussTomo.opNorm A⁻¹ ≤ Real.sqrt c := by
  obtain ⟨e,a,ha,hA',hi,hn,hp⟩ := inverse_coordinates A hA
  have H := (hp _).mpr (le_iff.mp h)
  rw [map_sub, map_smul, hA', hi, ← diagonal_smul, diagonal_sub] at H
  rw [← hn A⁻¹, hi]
  change ‖diagonal (fun i => (a i)⁻¹)‖ ≤ Real.sqrt c
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hs := H.diag_nonneg (i := i)
  simp only [diagonal_apply_eq, Pi.smul_apply, smul_eq_mul, sub_nonneg] at hs
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha i))]
  apply Real.le_sqrt_of_sq_le
  have hmul := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (ha i).le)
  simpa [sq, mul_assoc, (ha i).ne'] using hmul

omit [DecidableEq ι] in
theorem congruence_le (P : Matrix ι ι ℝ) {A B : Matrix ι ι ℝ} (h : A ≤ B) :
    Pᵀ*A*P ≤ Pᵀ*B*P := by
  apply le_iff.mpr
  simpa only [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul] using
    (le_iff.mp h).conjTranspose_mul_mul_same P

end helpers

/-! ### The symplectic form -/

lemma omega_sq (n : ℕ) : Omega (Fin n) * Omega (Fin n) = -1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Omega,
    Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp [hij, eq_comm]

lemma omega_t (n : ℕ) : (Omega (Fin n))ᵀ = -Omega (Fin n) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Omega]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · simp [hij, Ne.symm hij]

lemma pairDiag_comm {n : ℕ} (d : Fin n → ℝ) :
    pairDiag d * Omega (Fin n) = Omega (Fin n) * pairDiag d := by
  ext a b
  simp only [pairDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Omega]
  split_ifs with h <;> simp [h]

lemma pairDiag_omega {n : ℕ} (d : Fin n → ℝ) :
    (Omega (Fin n))ᵀ * pairDiag d * Omega (Fin n) = pairDiag d := by
  rw [Matrix.mul_assoc, pairDiag_comm, ← Matrix.mul_assoc, omega_t, Matrix.neg_mul, omega_sq,
    neg_neg, Matrix.one_mul]

lemma symp_right_inv {n : ℕ} (S : OscillatorCovariance (Fin n)) (hS : IsSymplectic S) :
    S * (-(Omega (Fin n) * Sᵀ * Omega (Fin n))) = 1 := by
  have : S * (Omega (Fin n) * Sᵀ * Omega (Fin n)) = -1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h := hS
    unfold IsSymplectic at h
    rw [h, omega_sq]
  rw [Matrix.mul_neg, this, neg_neg]

lemma symp_t {n : ℕ} (S : OscillatorCovariance (Fin n)) (hS : IsSymplectic S) :
    Sᵀ * Omega (Fin n) * S = Omega (Fin n) := by
  have h2 : -(Omega (Fin n) * Sᵀ * Omega (Fin n)) * S = 1 :=
    mul_eq_one_comm.mp (symp_right_inv S hS)
  calc Sᵀ * Omega (Fin n) * S
      = (-(Omega (Fin n) * Omega (Fin n))) * (Sᵀ * Omega (Fin n) * S) := by
        rw [omega_sq, neg_neg, Matrix.one_mul]
    _ = Omega (Fin n) * (-(Omega (Fin n) * Sᵀ * Omega (Fin n)) * S) := by noncomm_ring
    _ = Omega (Fin n) := by rw [h2, Matrix.mul_one]

/-! ### Lemma 12, deterministic part -/

theorem core12 {n : ℕ} (V Vhat S : OscillatorCovariance (Fin n)) (d : Fin n → ℝ) (ζ : ℝ)
    (hVpos : V.PosDef) (hunc : V⁻¹ ≤ (Omega (Fin n))ᵀ * V * Omega (Fin n))
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hlow : (Vhat - V).PosSemidef)
    (hup : ((2 * ζ / (1 - ζ)) • (V + 1) - (Vhat - V)).PosSemidef)
    (hW : IsWilliamsonDecomp Vhat S d) :
    AgnGaussTomo.opNorm (S⁻¹ * V * S⁻¹.transpose)⁻¹ ≤
      Real.sqrt (1 + 2 * ζ / (1 - ζ) * (AgnGaussTomo.opNorm V⁻¹ + 1)) := by
  set t := 2 * ζ / (1 - ζ) with htdef
  have ht : 0 ≤ t := div_nonneg (by positivity) (sub_nonneg.mpr hζ1.le)
  set c := 1 + t * (AgnGaussTomo.opNorm V⁻¹ + 1) with hcdef
  set D := pairDiag d with hDdef
  set K := Omega (Fin n) with hKdef
  set W := S⁻¹ * V * (S⁻¹)ᵀ with hWdef
  obtain ⟨hS, _, hdecomp⟩ := hW
  have hdet : IsUnit S.det := Matrix.isUnit_det_of_right_inverse (symp_right_inv S hS)
  have hsL := Matrix.nonsing_inv_mul S hdet
  have hstR : Sᵀ * (S⁻¹)ᵀ = 1 := by rw [← transpose_mul, hsL, transpose_one]
  have hWpos : W.PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hVpos.mul_mul_conjTranspose_same (B := S⁻¹) (vecMul_injective_of_isUnit
        (Matrix.isUnit_nonsing_inv_iff.mpr (S.isUnit_iff_isUnit_det.mpr hdet)))
  have hWi : W⁻¹ = Sᵀ * V⁻¹ * S := by
    simp only [hWdef, Matrix.mul_inv_rev, ← transpose_nonsing_inv,
      nonsing_inv_nonsing_inv _ hdet, mul_assoc]
  have hK : Sᵀ * K * S = K := symp_t S hS
  have hlow' : V ≤ Vhat := le_iff.mpr hlow
  have hWiD : W⁻¹ ≤ D := by
    rw [hWi]
    calc Sᵀ * V⁻¹ * S ≤ Sᵀ * (Kᵀ * Vhat * K) * S :=
           congruence_le S (hunc.trans (congruence_le K hlow'))
         _ = (Sᵀ*K*S)ᵀ * D * (Sᵀ*K*S) := by
           rw [hdecomp]; simp only [transpose_mul, transpose_transpose]; noncomm_ring
         _ = D := by rw [hK]; exact pairDiag_omega d
  have hupper : Vhat ≤ c • V := by
    have h0 : Vhat - V ≤ t • (V + 1) := le_iff.mpr hup
    have hId := identity_le_invNorm_smul V hVpos
    calc Vhat = V + (Vhat - V) := by abel
         _ ≤ V + t • (V + 1) := add_le_add le_rfl h0
         _ ≤ V + t • (V + AgnGaussTomo.opNorm V⁻¹ • V) :=
           add_le_add le_rfl (smul_le_smul_of_nonneg_left (add_le_add le_rfl hId) ht)
         _ = c • V := by rw [hcdef]; module
  have hDW : D ≤ c • W := by
    have H := congruence_le (S⁻¹)ᵀ hupper
    rw [transpose_transpose, hdecomp] at H
    have hleft : S⁻¹ * (S * pairDiag d * Sᵀ) * (S⁻¹)ᵀ = pairDiag d := by
      calc _ = (S⁻¹*S) * pairDiag d * (Sᵀ*(S⁻¹)ᵀ) := by noncomm_ring
           _ = pairDiag d := by rw [hsL,hstR,one_mul,mul_one]
    rw [hleft] at H
    rw [hDdef, hWdef]
    simpa only [mul_smul_comm, smul_mul_assoc] using H
  exact invNorm_le_sqrt W hWpos c (hWiD.trans hDW)

/-! ### Consequences of `V + iΩ ≥ 0` -/

lemma omega_anti {n : ℕ} (a b : InterleavedQuadrature (Fin n)) :
    Omega (Fin n) b a = -Omega (Fin n) a b := by
  have h := congrFun (congrFun (omega_t n) a) b
  simpa [Matrix.transpose_apply] using h

lemma valid_quad {n : ℕ} (V : OscillatorCovariance (Fin n)) (hV : IsValidCov V)
    (x y : InterleavedQuadrature (Fin n) → ℝ) (t : ℝ) :
    0 ≤ (∑ a, ∑ b, V a b * (x a * x b)) + t ^ 2 * (∑ a, ∑ b, V a b * (y a * y b)) -
      2 * t * (∑ a, ∑ b, Omega (Fin n) a b * (x a * y b)) := by
  set z : InterleavedQuadrature (Fin n) → ℂ := fun a => (x a : ℂ) + Complex.I * ((t * y a : ℝ) : ℂ)
    with hz
  have h := hV.2.dotProduct_mulVec_nonneg z
  have hre := (Complex.nonneg_iff.mp h).1
  have e : (star z ⬝ᵥ ((V.map (fun x : ℝ => (x : ℂ)) +
      Complex.I • (Omega (Fin n)).map (fun x : ℝ => (x : ℂ))) *ᵥ z)).re =
      ∑ a, ∑ b, (V a b * (x a * x b + t ^ 2 * (y a * y b)) -
        t * Omega (Fin n) a b * (x a * y b - y a * x b)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [hz, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Pi.star_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  rw [e] at hre
  have hanti : (∑ a, ∑ b, Omega (Fin n) a b * (y a * x b)) =
      -(∑ a, ∑ b, Omega (Fin n) a b * (x a * y b)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [omega_anti]
    ring
  have hsplit : (∑ a, ∑ b, (V a b * (x a * x b + t ^ 2 * (y a * y b)) -
        t * Omega (Fin n) a b * (x a * y b - y a * x b))) =
      (∑ a, ∑ b, V a b * (x a * x b)) + t ^ 2 * (∑ a, ∑ b, V a b * (y a * y b)) -
        t * (∑ a, ∑ b, Omega (Fin n) a b * (x a * y b)) +
        t * (∑ a, ∑ b, Omega (Fin n) a b * (y a * x b)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  rw [hsplit, hanti] at hre
  linarith

lemma quad_eq {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    dotProduct x (M.mulVec y) = ∑ a, ∑ b, M a b * (x a * y b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma valid_posDef {n : ℕ} (V : OscillatorCovariance (Fin n)) (hV : IsValidCov V) : V.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · show Matrix.conjTranspose V = V
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hV.1
  · intro x hx
    rw [star_trivial, quad_eq]
    set y := (Omega (Fin n)).mulVec x with hy
    have hc : 0 < ∑ a, x a * x a := by
      have : 0 < dotProduct x x := by
        rcases Function.ne_iff.mp hx with ⟨a, ha⟩
        exact lt_of_lt_of_le (mul_self_pos.mpr ha) (by
          simpa [dotProduct] using Finset.single_le_sum (f := fun b => x b * x b)
            (fun b _ => mul_self_nonneg (x b)) (Finset.mem_univ a))
      simpa [dotProduct] using this
    have hxy : (∑ a, ∑ b, Omega (Fin n) a b * (x a * y b)) = -(∑ a, x a * x a) := by
      rw [← quad_eq, hy, Matrix.mulVec_mulVec, omega_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
      simp [dotProduct]
    have hA0 := valid_quad V hV x 0 0
    have hB0 := valid_quad V hV y 0 0
    simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hA0 hB0
    set A := ∑ a, ∑ b, V a b * (x a * x b)
    set B := ∑ a, ∑ b, V a b * (y a * y b)
    set c := ∑ a, x a * x a
    by_contra hA
    have hA' : A = 0 := le_antisymm (not_lt.mp hA) hA0
    have hq := valid_quad V hV x y (-(c / (B + 1)))
    rw [hxy] at hq
    change 0 ≤ A + (-(c / (B + 1))) ^ 2 * B - 2 * (-(c / (B + 1))) * -c at hq
    rw [hA'] at hq
    have hB1 : 0 < B + 1 := by linarith
    have key : (-(c / (B + 1))) ^ 2 * B - 2 * (-(c / (B + 1))) * -c =
        c ^ 2 * (-B - 2) / (B + 1) ^ 2 := by
      field_simp
      ring
    rw [zero_add, key] at hq
    have : c ^ 2 * (-B - 2) / (B + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · have : 0 < c ^ 2 := by positivity
        nlinarith
      · positivity
    linarith

lemma valid_unc {n : ℕ} (V : OscillatorCovariance (Fin n)) (hV : IsValidCov V) :
    V⁻¹ ≤ (Omega (Fin n))ᵀ * V * Omega (Fin n) := by
  have hVpos := valid_posDef V hV
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hVpos.isUnit
  have hVi : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdet
  have hVt : Vᵀ = V := hV.1
  have hVit : (V⁻¹)ᵀ = V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hVt]
  apply le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · show Matrix.conjTranspose _ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, hVt, hVit, Matrix.transpose_transpose, Matrix.mul_assoc]
  · intro u
    rw [star_trivial]
    have hq := valid_quad V hV (V⁻¹.mulVec u) ((Omega (Fin n)).mulVec u) (-1)
    rw [← quad_eq, ← quad_eq, ← quad_eq] at hq
    have e1 : dotProduct (V⁻¹.mulVec u) (V.mulVec (V⁻¹.mulVec u)) = dotProduct u (V⁻¹.mulVec u) := by
      rw [Matrix.mulVec_mulVec, hVi, Matrix.one_mulVec, dotProduct_comm]
    have e2 : dotProduct ((Omega (Fin n)).mulVec u) (V.mulVec ((Omega (Fin n)).mulVec u)) =
        dotProduct u (((Omega (Fin n))ᵀ * V * Omega (Fin n)).mulVec u) := by
      conv_lhs => arg 1; rw [← Matrix.vecMul_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e3 : dotProduct (V⁻¹.mulVec u) ((Omega (Fin n)).mulVec ((Omega (Fin n)).mulVec u)) =
        -dotProduct u (V⁻¹.mulVec u) := by
      rw [Matrix.mulVec_mulVec, omega_sq, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg,
        dotProduct_comm]
    rw [e1, e2, e3] at hq
    rw [Matrix.sub_mulVec, dotProduct_sub]
    linarith

/-! ### Lemma 12, sample-size parts -/

lemma nh_eq (n : ℕ) (δ : ℝ) : NhBound n δ = 80 * (chi (2 * n) δ) ^ 2 := by
  unfold NhBound chi
  push_cast
  ring

lemma chi_pos {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) : 0 < chi (2 * n) δ := by
  unfold chi
  have h1 : 0 < Real.sqrt ((2 * n : ℕ) : ℝ) := Real.sqrt_pos.mpr (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith)
  have h2 := Real.sqrt_nonneg (2 * Real.log (2 / δ))
  linarith

lemma part3 (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (N : ℕ) (hN : NhBound n δ < N) :
    zeta (chi (2 * n) δ) N ≤ 1 / 4 := by
  have hχ : 0 < chi (2 * n) δ := chi_pos hn δ
  rw [nh_eq] at hN
  have hNpos : (0 : ℝ) < N := by nlinarith
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hx0 : 0 ≤ chi (2 * n) δ / Real.sqrt N := div_nonneg hχ.le hspos.le
  have hx2 : (chi (2 * n) δ / Real.sqrt N) ^ 2 < 1 / 80 := by
    rw [div_pow, hsN, div_lt_iff₀ hNpos]
    linarith
  have hz : zeta (chi (2 * n) δ) N =
      2 * (chi (2 * n) δ / Real.sqrt N) + 2 * (chi (2 * n) δ / Real.sqrt N) ^ 2 := by
    unfold zeta
    rw [div_pow, hsN]
    ring
  rw [hz]
  have hx1 : chi (2 * n) δ / Real.sqrt N < 0.11181 := by nlinarith
  nlinarith

lemma part4 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → NhBound n δ ≤ C * n := by
  have hL : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  refine ⟨320 * (1 + Real.log (2 / δ)), by positivity, fun n hn => ?_⟩
  unfold NhBound
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (2 * Real.log (2 / δ)) ^ 2 = 2 * Real.log (2 / δ) :=
    Real.sq_sqrt (by positivity)
  have hab : (Real.sqrt (2 * (n : ℝ)) + Real.sqrt (2 * Real.log (2 / δ))) ^ 2 ≤
      2 * (Real.sqrt (2 * (n : ℝ)) ^ 2 + Real.sqrt (2 * Real.log (2 / δ)) ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt (2 * (n : ℝ)) - Real.sqrt (2 * Real.log (2 / δ)))]
  rw [h1, h2] at hab
  nlinarith

/-! ### Physicality of a Gaussian state's covariance -/

/-- Interleaved and grouped quadrature indices. -/
def gEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin n ⊕ Fin n where
  toFun a := if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1
  invFun b := Sum.elim (fun j => (j, 0)) (fun j => (j, 1)) b
  left_inv a := by
    obtain ⟨j, c⟩ := a
    fin_cases c <;> rfl
  right_inv b := by
    cases b <;> rfl

lemma omegaG_submatrix (n : ℕ) :
    (Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0).submatrix (gEquiv n) (gEquiv n) =
      Omega (Fin n) := by
  ext ⟨j, c⟩ ⟨k, d⟩
  fin_cases c <;> fin_cases d <;>
    simp [gEquiv, Omega, Matrix.fromBlocks, Matrix.one_apply, eq_comm] <;> split_ifs <;> simp

lemma gauss_physical {n : ℕ} (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) :
    V.PosDef ∧ V⁻¹ ≤ (Omega (Fin n))ᵀ * V * Omega (Fin n) := by
  set e := gEquiv n with he
  set S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (1 / 2 : ℝ) • V.submatrix e.symm e.symm
    with hSdef
  set μ : Fin n ⊕ Fin n → ℝ := fun b => m (e.symm b) with hμdef
  have hm : (fun a : InterleavedQuadrature (Fin n) =>
      μ (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)) = m := by
    funext a
    obtain ⟨j, c⟩ := a
    fin_cases c <;> simp [hμdef, he, gEquiv]
  have hV : (fun a b : InterleavedQuadrature (Fin n) =>
      2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
        (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) = V := by
    funext a b
    obtain ⟨j, c⟩ := a
    obtain ⟨k, d⟩ := b
    fin_cases c <;> fin_cases d <;> simp [hSdef, he, gEquiv]
  have hg : BosonicLearn.IsGaussianState ρ μ S := by
    unfold BosonicLearn.IsGaussianState
    rw [hm, hV]
    exact hρ
  have hS : S.PosDef := (BosonicResources.gaussian_overlap ρ ρ μ μ S S hg hg).1
  have hVS : V = ((2 : ℝ) • S).submatrix e e := by
    ext a b
    simp [hSdef]
  have hVpos : V.PosDef := by
    rw [hVS]
    exact (hS.smul (by norm_num : (0 : ℝ) < 2)).submatrix e.injective
  refine ⟨hVpos, ?_⟩
  have hunc := BosonicResources.gaussian_covariance_uncertainty ρ μ S hg
  change (S - (1/4:ℝ) • ((Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0)ᵀ *
    S⁻¹ * (Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0))).PosSemidef at hunc
  have hsub := hunc.submatrix e
  have hSe : S.submatrix e e = (1 / 2 : ℝ) • V := by
    ext a b
    simp [hSdef]
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hVpos.isUnit
  have hinvhalf : ((1 / 2 : ℝ) • V)⁻¹ = (2 : ℝ) • V⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul V hdet]
    norm_num
  have hX : ((Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0)ᵀ * S⁻¹ *
      (Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0)).submatrix e e =
      (Omega (Fin n))ᵀ * ((2 : ℝ) • V⁻¹) * Omega (Fin n) := by
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
      ← Matrix.transpose_submatrix, omegaG_submatrix, ← hinvhalf, ← hSe,
      Matrix.inv_submatrix_equiv]
  have hsub' : ((1 / 2 : ℝ) • V - (1 / 4 : ℝ) •
      ((Omega (Fin n))ᵀ * ((2 : ℝ) • V⁻¹) * Omega (Fin n))).PosSemidef := by
    convert hsub using 1
    rw [← hX, ← hSe]
    ext a b
    simp [Matrix.submatrix_apply]
  have h2 : (V - (Omega (Fin n))ᵀ * V⁻¹ * Omega (Fin n)).PosSemidef := by
    convert hsub'.smul (show (0 : ℝ) ≤ 2 by norm_num) using 1
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    ring
  have h3 : (Omega (Fin n))ᵀ * V⁻¹ * Omega (Fin n) ≤ V := le_iff.mpr h2
  have h4 := congruence_le (Omega (Fin n))ᵀ h3
  have hOO : Omega (Fin n) * (Omega (Fin n))ᵀ = 1 := by
    rw [omega_t, Matrix.mul_neg, omega_sq, neg_neg]
  have hL : ((Omega (Fin n))ᵀ)ᵀ * ((Omega (Fin n))ᵀ * V⁻¹ * Omega (Fin n)) * (Omega (Fin n))ᵀ =
      V⁻¹ := by
    rw [Matrix.transpose_transpose]
    calc Omega (Fin n) * ((Omega (Fin n))ᵀ * V⁻¹ * Omega (Fin n)) * (Omega (Fin n))ᵀ
        = (Omega (Fin n) * (Omega (Fin n))ᵀ) * V⁻¹ * (Omega (Fin n) * (Omega (Fin n))ᵀ) := by
          noncomm_ring
      _ = V⁻¹ := by rw [hOO, Matrix.one_mul, Matrix.mul_one]
  have hR : ((Omega (Fin n))ᵀ)ᵀ * V * (Omega (Fin n))ᵀ = (Omega (Fin n))ᵀ * V * Omega (Fin n) := by
    rw [Matrix.transpose_transpose, omega_t]
    noncomm_ring
  rw [hL, hR] at h4
  exact h4

end

end W70L

-- PART2

namespace W70L

noncomputable section

lemma gaussLaw_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (μ : κ → ℝ) (C : Matrix κ κ ℝ) (hC : C.PosSemidef) :
    (gaussLaw (μ ∘ e) (C.submatrix e e)).map (fun z b => z (e.symm b)) = gaussLaw μ C := by
  have hC' : (C.submatrix e e).PosSemidef := hC.submatrix e
  have : IsFiniteMeasure (gaussLaw (μ ∘ e) (C.submatrix e e)) := by
    unfold gaussLaw
    infer_instance
  have : IsFiniteMeasure (gaussLaw μ C) := by
    unfold gaussLaw
    infer_instance
  apply W70.pcf_ext
  intro ξ
  rw [W70.pcf_gaussLaw μ C hC]
  unfold W70.pcf
  rw [integral_map (measurable_pi_lambda _ (fun b => measurable_pi_apply (e.symm b))).aemeasurable
    (W70.cont_char ξ).aestronglyMeasurable]
  have h1 : ∀ z : ι → ℝ, (∑ b, ξ b * z (e.symm b)) = ∑ a, (ξ ∘ e) a * z a := by
    intro z
    rw [← e.sum_comp (fun b => ξ b * z (e.symm b))]
    simp
  simp_rw [h1]
  have := W70.pcf_gaussLaw (μ ∘ e) (C.submatrix e e) hC' (ξ ∘ e)
  unfold W70.pcf at this
  rw [this]
  have hm : (∑ a, (ξ ∘ e) a * (μ ∘ e) a) = ∑ b, ξ b * μ b :=
    e.sum_comp (fun b => ξ b * μ b)
  have hq : (∑ a, ∑ b, (ξ ∘ e) a * C.submatrix e e a b * (ξ ∘ e) b) =
      ∑ a, ∑ b, ξ a * C a b * ξ b := by
    rw [← e.sum_comp (fun a => ∑ b, ξ a * C a b * ξ b)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← e.sum_comp (fun b => ξ (e a) * C (e a) b * ξ b)]
    rfl
  rw [hm, hq]

lemma lemma9_psd {n N : ℕ} (hN : 1 ≤ N) (μ : InterleavedQuadrature (Fin n) → ℝ)
    (C : OscillatorCovariance (Fin n)) (hC : C.PosDef) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    WithProbAtLeast (Measure.pi fun _ : Fin N => gaussLaw μ C) (1 - δ) (fun x =>
      (empCov x - (1 - zeta (chi (2 * n) δ) N) • C).PosSemidef ∧
      ((1 + zeta (chi (2 * n) δ) N) • C - empCov x).PosSemidef) := by
  set e : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv with he
  have hC' : (C.submatrix e.symm e.symm).PosDef := hC.submatrix e.symm.injective
  obtain ⟨E, hEm, hEp, hE⟩ :=
    (GaussEITomo.lemma_9 (n * 2) N hN (μ ∘ e.symm) (C.submatrix e.symm e.symm) hC' δ hδ0 hδ1).2
  set Φ : (Fin N → Fin (n * 2) → ℝ) → (Fin N → InterleavedQuadrature (Fin n) → ℝ) :=
    fun x i a => x i (e a) with hΦdef
  set Ψ : (Fin N → InterleavedQuadrature (Fin n) → ℝ) → (Fin N → Fin (n * 2) → ℝ) :=
    fun y i k => y i (e.symm k) with hΨdef
  have hΦ : Measurable Φ := by
    rw [hΦdef]
    fun_prop
  have hΨ : Measurable Ψ := by
    rw [hΨdef]
    fun_prop
  have hmap : (Measure.pi fun _ : Fin N =>
      gaussLaw (μ ∘ e.symm) (C.submatrix e.symm e.symm)).map Φ =
      Measure.pi fun _ : Fin N => gaussLaw μ C := by
    have hre := gaussLaw_reindex e.symm μ C hC.posSemidef
    simp only [Equiv.symm_symm] at hre
    have hsf : ∀ _ : Fin N, SigmaFinite ((gaussLaw (μ ∘ e.symm)
        (C.submatrix e.symm e.symm)).map (fun z a => z (e a))) := by
      intro _
      rw [hre]
      unfold gaussLaw
      infer_instance
    rw [hΦdef, Measure.pi_map_pi (hμ := hsf) (fun _ => (by fun_prop : Measurable
      (fun (z : Fin (n * 2) → ℝ) (a : InterleavedQuadrature (Fin n)) => z (e a))).aemeasurable)]
    congr 1
    funext _
    exact hre
  refine ⟨Ψ ⁻¹' E, hΨ hEm, ?_, ?_⟩
  · rw [← hmap, Measure.map_apply hΦ (hΨ hEm)]
    have : Φ ⁻¹' (Ψ ⁻¹' E) = E := by
      ext x
      simp [hΦdef, hΨdef]
    rw [this]
    exact hEp
  · intro y hy
    obtain ⟨_, h1, h2⟩ := hE (Ψ y) hy
    have hemp : empCov (Ψ y) = (empCov y).submatrix e.symm e.symm := by
      ext k l
      simp [empCov, sampleMean, hΨdef]
    have hchi : chi (n * 2) δ = chi (2 * n) δ := by rw [Nat.mul_comm]
    rw [hemp, hchi] at h1 h2
    constructor
    · have h1' := h1.submatrix e
      convert h1' using 1
      ext a b
      simp
    · have h2' := h2.submatrix e
      convert h2' using 1
      ext a b
      simp

lemma hetLaw_gauss {n : ℕ} (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) (hVpos : V.PosDef) :
    hetLaw ρ.coefficients = gaussLaw m ((1 / 2 : ℝ) • (V + 1)) := by
  have hC : ((1 / 2 : ℝ) • (V + 1)).PosSemidef :=
    ((hVpos.add Matrix.PosDef.one).smul (by norm_num : (0 : ℝ) < 1 / 2)).posSemidef
  have := W70.hetLaw_finite ρ
  have : IsFiniteMeasure (gaussLaw m ((1 / 2 : ℝ) • (V + 1))) := by
    unfold gaussLaw
    infer_instance
  apply W70.pcf_ext
  intro ξ
  rw [W70.pcf_hetLaw, W70.pcf_gaussLaw _ _ hC, hρ.2, Complex.ofReal_exp, ← Complex.exp_add]
  have e1 : (∑ a, ∑ b, ξ a * ((1 / 2 : ℝ) • (V + 1)) a b * ξ b) =
      (varianceForm V ξ + ∑ a, ξ a ^ 2) / 2 := by
    have hrow : ∀ a, (∑ b, ξ a * ((1 / 2 : ℝ) • (V + 1)) a b * ξ b) =
        (1 / 2) * (∑ b, ξ a * V a b * ξ b) + (1 / 2) * ξ a ^ 2 := by
      intro a
      have hsplit : ∀ b, ξ a * ((1 / 2 : ℝ) • (V + 1)) a b * ξ b =
          (1 / 2) * (ξ a * V a b * ξ b) + (1 / 2) * (if a = b then ξ a * ξ b else 0) := by
        intro b
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      ring
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold varianceForm
    ring
  have e2 : meanForm m ξ = ∑ a, ξ a * m a := rfl
  rw [e1, e2]
  congr 1
  push_cast
  ring

theorem part2 (n : ℕ) (hn : 1 ≤ n) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ)
    (hN : 1 ≤ N) (hz : zeta (chi (2 * n) δ) N ≤ 1 / 4) :
    WithProbAtLeast (Measure.pi fun _ : Fin N => hetLaw ρ.coefficients) (1 - δ) (fun r =>
      ∀ (S : OscillatorCovariance (Fin n)) (d : Fin n → ℝ),
        IsWilliamsonDecomp (hetEstimate n δ r).2 S d →
        AgnGaussTomo.opNorm (S⁻¹ * V * S⁻¹.transpose)⁻¹ ≤
          Real.sqrt (5 / 3 + 2 / 3 * AgnGaussTomo.opNorm V⁻¹)) := by
  obtain ⟨hVpos, hunc⟩ := gauss_physical ρ m V hρ
  have hCpos : ((1 / 2 : ℝ) • (V + 1)).PosDef :=
    (hVpos.add Matrix.PosDef.one).smul (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hetLaw_gauss ρ m V hρ hVpos]
  obtain ⟨E, hEm, hEp, hE⟩ := lemma9_psd hN m ((1 / 2 : ℝ) • (V + 1)) hCpos δ hδ0 hδ1
  refine ⟨E, hEm, hEp, fun r hr S d hW => ?_⟩
  obtain ⟨h1, h2⟩ := hE r hr
  have hχ : 0 < chi (2 * n) δ := chi_pos hn δ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hζpos : 0 < zeta (chi (2 * n) δ) N := by
    unfold zeta
    have : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    positivity
  set ζ := zeta (chi (2 * n) δ) N with hζdef
  have hζ1 : ζ < 1 := by linarith
  have h1ζ : 0 < 1 - ζ := by linarith
  have hVhat : (hetEstimate n δ r).2 = (2 / (1 - ζ)) • empCov r - 1 := rfl
  rw [hVhat] at hW
  have hlow : ((2 / (1 - ζ)) • empCov r - 1 - V).PosSemidef := by
    have heq : (2 / (1 - ζ)) • empCov r - 1 - V =
        (2 / (1 - ζ)) • (empCov r - (1 - ζ) • ((1 / 2 : ℝ) • (V + 1))) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact h1.smul (by positivity)
  have hup : ((2 * ζ / (1 - ζ)) • (V + 1) - ((2 / (1 - ζ)) • empCov r - 1 - V)).PosSemidef := by
    have heq : (2 * ζ / (1 - ζ)) • (V + 1) - ((2 / (1 - ζ)) • empCov r - 1 - V) =
        (2 / (1 - ζ)) • ((1 + ζ) • ((1 / 2 : ℝ) • (V + 1)) - empCov r) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact h2.smul (by positivity)
  have hcore := core12 V _ S d ζ hVpos hunc hζpos hζ1 hlow hup hW
  refine hcore.trans (Real.sqrt_le_sqrt ?_)
  have hn0 : 0 ≤ AgnGaussTomo.opNorm V⁻¹ := norm_nonneg _
  have hq : 2 * ζ / (1 - ζ) ≤ 2 / 3 := by
    rw [div_le_iff₀ h1ζ]
    linarith
  nlinarith

end

end W70L

end L12sec

-- T17

section T17sec

open Matrix
open scoped Matrix MatrixOrder ComplexOrder ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (traceSize NuclearExpansion)

namespace W70T

noncomputable section

/-- Complex quadratic forms of a real symmetric-plus-antisymmetric matrix. -/
lemma cquad {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) (z : ι → ℂ) :
    star z ⬝ᵥ ((A.map (fun x : ℝ => (x : ℂ)) + Complex.I • B.map (fun x : ℝ => (x : ℂ))) *ᵥ z) =
      ∑ a, ∑ b, ((A a b * ((z a).re * (z b).re + (z a).im * (z b).im) -
          B a b * ((z a).re * (z b).im - (z a).im * (z b).re) : ℝ) : ℂ) +
        Complex.I * ∑ a, ∑ b, ((A a b * ((z a).re * (z b).im - (z a).im * (z b).re) +
          B a b * ((z a).re * (z b).re + (z a).im * (z b).im) : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  apply Complex.ext <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def] <;> ring

lemma sym_sum_zero {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (hA : ∀ a b, A b a = A a b)
    (x y : ι → ℝ) : ∑ a, ∑ b, A a b * (x a * y b - y a * x b) = 0 := by
  have h : ∑ a, ∑ b, A a b * (y a * x b) = ∑ a, ∑ b, A a b * (x a * y b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hA]
    ring
  simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]

lemma anti_sum_zero {ι : Type} [Fintype ι] (B : Matrix ι ι ℝ) (hB : ∀ a b, B b a = -B a b)
    (x y : ι → ℝ) : ∑ a, ∑ b, B a b * (x a * x b + y a * y b) = 0 := by
  have h : ∑ a, ∑ b, B a b * (x a * x b + y a * y b) =
      -∑ a, ∑ b, B a b * (x a * x b + y a * y b) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hB]
    ring
  linarith

lemma psd_complexify {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    (A.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  have hsym : ∀ a b, A b a = A a b := fun a b => by
    have := congrFun (congrFun hA.isHermitian a) b
    simpa [Matrix.conjTranspose_apply] using this
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext a b
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, hsym a b]
    simp
  · intro z
    have hz := cquad A 0 z
    simp only [Matrix.map_zero, Complex.ofReal_zero, smul_zero, add_zero, Matrix.zero_apply,
      zero_mul, sub_zero] at hz
    rw [hz]
    have him : ∑ a, ∑ b, ((A a b * ((z a).re * (z b).im - (z a).im * (z b).re) : ℝ) : ℂ) = 0 := by
      have := sym_sum_zero A hsym (fun a => (z a).re) (fun a => (z a).im)
      exact_mod_cast this
    rw [him, mul_zero, add_zero]
    have hre : 0 ≤ ∑ a, ∑ b, A a b * ((z a).re * (z b).re + (z a).im * (z b).im) := by
      have h1 := hA.dotProduct_mulVec_nonneg (fun a => (z a).re)
      have h2 := hA.dotProduct_mulVec_nonneg (fun a => (z a).im)
      rw [star_trivial, W70L.quad_eq] at h1 h2
      have : ∑ a, ∑ b, A a b * ((z a).re * (z b).re + (z a).im * (z b).im) =
          (∑ a, ∑ b, A a b * ((z a).re * (z b).re)) + ∑ a, ∑ b, A a b * ((z a).im * (z b).im) := by
        simp only [mul_add, Finset.sum_add_distrib]
      rw [this]
      linarith
    exact_mod_cast hre

lemma gauss_valid {n : ℕ} (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) : IsValidCov V := by
  obtain ⟨hVpos, hunc⟩ := W70L.gauss_physical ρ m V hρ
  have hVt : V.transpose = V := hρ.1.2.1
  have hsym : ∀ a b, V b a = V a b := fun a b => by
    have := congrFun (congrFun hVt a) b
    simpa [Matrix.transpose_apply] using this
  have hanti : ∀ a b, Omega (Fin n) b a = -Omega (Fin n) a b := W70L.omega_anti
  refine ⟨hVt, ?_⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext a b
    rw [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      hsym a b, hanti a b]
    apply Complex.ext <;> simp
  · intro z
    rw [cquad]
    set x : InterleavedQuadrature (Fin n) → ℝ := fun a => (z a).re
    set y : InterleavedQuadrature (Fin n) → ℝ := fun a => (z a).im
    have him : ∑ a, ∑ b, ((V a b * ((z a).re * (z b).im - (z a).im * (z b).re) +
        Omega (Fin n) a b * ((z a).re * (z b).re + (z a).im * (z b).im) : ℝ) : ℂ) = 0 := by
      have h1 := sym_sum_zero V hsym x y
      have h2 := anti_sum_zero (Omega (Fin n)) hanti x y
      have : ∑ a, ∑ b, (V a b * ((z a).re * (z b).im - (z a).im * (z b).re) +
          Omega (Fin n) a b * ((z a).re * (z b).re + (z a).im * (z b).im)) = 0 := by
        simp only [Finset.sum_add_distrib]
        simp only [x, y] at h1 h2
        rw [h1, h2, add_zero]
      exact_mod_cast this
    rw [him, mul_zero, add_zero]
    -- the real part
    have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hVpos.isUnit
    have hVi : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdet
    have hVit : (V⁻¹).transpose = V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hVt]
    set w := x - V⁻¹.mulVec ((Omega (Fin n)).mulVec y) with hw
    have hw0 := hVpos.posSemidef.dotProduct_mulVec_nonneg w
    rw [star_trivial] at hw0
    have hsymdot : ∀ u v : InterleavedQuadrature (Fin n) → ℝ,
        dotProduct u (V.mulVec v) = dotProduct v (V.mulVec u) := by
      intro u v
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hVt, dotProduct_comm]
    have hexp : dotProduct w (V.mulVec w) =
        dotProduct x (V.mulVec x) - 2 * dotProduct x ((Omega (Fin n)).mulVec y) +
          dotProduct ((Omega (Fin n)).mulVec y) (V⁻¹.mulVec ((Omega (Fin n)).mulVec y)) := by
      have e1 : V.mulVec (V⁻¹.mulVec ((Omega (Fin n)).mulVec y)) = (Omega (Fin n)).mulVec y := by
        rw [Matrix.mulVec_mulVec, hVi, Matrix.one_mulVec]
      rw [hw, Matrix.mulVec_sub, e1, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        hsymdot (V⁻¹.mulVec ((Omega (Fin n)).mulVec y)) x, e1, dotProduct_comm
        (V⁻¹.mulVec ((Omega (Fin n)).mulVec y)) ((Omega (Fin n)).mulVec y)]
      ring
    have hO : (Omega (Fin n))ᵀ * V⁻¹ * Omega (Fin n) ≤ V := by
      have h := W70L.congruence_le (Omega (Fin n)) hunc
      have : (Omega (Fin n))ᵀ * ((Omega (Fin n))ᵀ * V * Omega (Fin n)) * Omega (Fin n) = V := by
        rw [W70L.omega_t]
        calc -Omega (Fin n) * (-Omega (Fin n) * V * Omega (Fin n)) * Omega (Fin n)
            = (Omega (Fin n) * Omega (Fin n)) * V * (Omega (Fin n) * Omega (Fin n)) := by
              noncomm_ring
          _ = V := by rw [W70L.omega_sq]; noncomm_ring
      rwa [this] at h
    have hOy := (le_iff.mp hO).dotProduct_mulVec_nonneg y
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hOy
    have e2 : dotProduct y (((Omega (Fin n))ᵀ * V⁻¹ * Omega (Fin n)).mulVec y) =
        dotProduct ((Omega (Fin n)).mulVec y) (V⁻¹.mulVec ((Omega (Fin n)).mulVec y)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hreal : 0 ≤ ∑ a, ∑ b, (V a b * ((z a).re * (z b).re + (z a).im * (z b).im) -
        Omega (Fin n) a b * ((z a).re * (z b).im - (z a).im * (z b).re)) := by
      have hanti2 : (∑ a, ∑ b, Omega (Fin n) a b * (y a * x b)) =
          -(∑ a, ∑ b, Omega (Fin n) a b * (x a * y b)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [hanti]
        ring
      have hsplit : ∑ a, ∑ b, (V a b * ((z a).re * (z b).re + (z a).im * (z b).im) -
          Omega (Fin n) a b * ((z a).re * (z b).im - (z a).im * (z b).re)) =
          (∑ a, ∑ b, V a b * (x a * x b)) + (∑ a, ∑ b, V a b * (y a * y b)) -
            (∑ a, ∑ b, Omega (Fin n) a b * (x a * y b)) +
            (∑ a, ∑ b, Omega (Fin n) a b * (y a * x b)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        simp only [x, y]
        ring
      rw [hsplit, hanti2, ← W70L.quad_eq, ← W70L.quad_eq, ← W70L.quad_eq]
      rw [hexp] at hw0
      rw [e2] at hOy
      linarith
    exact_mod_cast hreal

lemma sqrt_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℝ) (hA : A.PosSemidef) :
    CFC.sqrt (A.submatrix e e) = (CFC.sqrt A).submatrix e e := by
  have hA0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  apply CFC.sqrt_unique
  · rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self A hA0]
  · rw [Matrix.nonneg_iff_posSemidef]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).submatrix e

lemma invSqrt_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℝ) (hA : A.PosSemidef) :
    invSqrt (A.submatrix e e) = (invSqrt A).submatrix e e := by
  unfold invSqrt
  rw [sqrt_submatrix e A hA, Matrix.inv_submatrix_equiv]

lemma vnorm2_comp {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : κ → ℝ) :
    vnorm2 (v ∘ e) = vnorm2 v := by
  unfold vnorm2
  congr 1
  exact e.sum_comp (fun b => v b ^ 2)

lemma vnorm2_smul {ι : Type} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    vnorm2 (c • v) = |c| * vnorm2 v := by
  unfold vnorm2
  have : (∑ a, (c • v) a ^ 2) = c ^ 2 * ∑ a, v a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma lemma9_full {n N : ℕ} (hN : 1 ≤ N) (μ : InterleavedQuadrature (Fin n) → ℝ)
    (C : OscillatorCovariance (Fin n)) (hC : C.PosDef) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    WithProbAtLeast (Measure.pi fun _ : Fin N => gaussLaw μ C) (1 - δ) (fun x =>
      vnorm2 ((invSqrt C).mulVec (sampleMean x - μ)) ≤ chi (2 * n) δ / Real.sqrt N ∧
      (empCov x - (1 - zeta (chi (2 * n) δ) N) • C).PosSemidef ∧
      ((1 + zeta (chi (2 * n) δ) N) • C - empCov x).PosSemidef) := by
  set e : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv with he
  have hC' : (C.submatrix e.symm e.symm).PosDef := hC.submatrix e.symm.injective
  obtain ⟨E, hEm, hEp, hE⟩ :=
    (GaussEITomo.lemma_9 (n * 2) N hN (μ ∘ e.symm) (C.submatrix e.symm e.symm) hC' δ hδ0 hδ1).2
  set Φ : (Fin N → Fin (n * 2) → ℝ) → (Fin N → InterleavedQuadrature (Fin n) → ℝ) :=
    fun x i a => x i (e a) with hΦdef
  set Ψ : (Fin N → InterleavedQuadrature (Fin n) → ℝ) → (Fin N → Fin (n * 2) → ℝ) :=
    fun y i k => y i (e.symm k) with hΨdef
  have hΦ : Measurable Φ := by
    rw [hΦdef]
    fun_prop
  have hΨ : Measurable Ψ := by
    rw [hΨdef]
    fun_prop
  have hmap : (Measure.pi fun _ : Fin N =>
      gaussLaw (μ ∘ e.symm) (C.submatrix e.symm e.symm)).map Φ =
      Measure.pi fun _ : Fin N => gaussLaw μ C := by
    have hre := W70L.gaussLaw_reindex e.symm μ C hC.posSemidef
    simp only [Equiv.symm_symm] at hre
    have hsf : ∀ _ : Fin N, SigmaFinite ((gaussLaw (μ ∘ e.symm)
        (C.submatrix e.symm e.symm)).map (fun z a => z (e a))) := by
      intro _
      rw [hre]
      unfold gaussLaw
      infer_instance
    rw [hΦdef, Measure.pi_map_pi (hμ := hsf) (fun _ => (by fun_prop : Measurable
      (fun (z : Fin (n * 2) → ℝ) (a : InterleavedQuadrature (Fin n)) => z (e a))).aemeasurable)]
    congr 1
    funext _
    exact hre
  refine ⟨Ψ ⁻¹' E, hΨ hEm, ?_, ?_⟩
  · rw [← hmap, Measure.map_apply hΦ (hΨ hEm)]
    have : Φ ⁻¹' (Ψ ⁻¹' E) = E := by
      ext x
      simp [hΦdef, hΨdef]
    rw [this]
    exact hEp
  · intro y hy
    obtain ⟨h0, h1, h2⟩ := hE (Ψ y) hy
    have hemp : empCov (Ψ y) = (empCov y).submatrix e.symm e.symm := by
      ext k l
      simp [empCov, sampleMean, hΨdef]
    have hmean : sampleMean (Ψ y) - μ ∘ e.symm = (sampleMean y - μ) ∘ e.symm := by
      ext k
      simp [sampleMean, hΨdef]
    have hchi : chi (n * 2) δ = chi (2 * n) δ := by rw [Nat.mul_comm]
    rw [hemp, hchi] at h1 h2
    rw [hmean, hchi, invSqrt_submatrix e.symm C hC.posSemidef,
      Matrix.submatrix_mulVec_equiv, vnorm2_comp] at h0
    simp only [Equiv.symm_symm] at h0
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h0
    refine ⟨h0, ?_, ?_⟩
    · have h1' := h1.submatrix e
      convert h1' using 1
      ext a b
      simp
    · have h2' := h2.submatrix e
      convert h2' using 1
      ext a b
      simp

lemma traceSize_neg_le {I : Type} (X : Matrix I I ℂ) : traceSize (-X) ≤ traceSize X := by
  unfold traceSize
  refine le_iInf (fun e => ?_)
  let e' : NuclearExpansion (-X) :=
    { left := fun k => -e.left k
      right := e.right
      summable := by simpa [norm_neg] using e.summable
      coefficients := by
        intro i j
        rw [Matrix.neg_apply, e.coefficients i j, ← tsum_neg]
        congr 1
        funext k
        simp }
  calc ⨅ e : NuclearExpansion (-X), ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖)
      ≤ ENNReal.ofReal (∑' k, ‖e'.left k‖ * ‖e'.right k‖) := iInf_le _ e'
    _ = ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖) := by simp [e', norm_neg]

lemma trace_mul_psd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (X B : Matrix ι ι ℝ)
    (hX : X.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (X * B).trace := by
  set R := CFC.sqrt B with hR
  have hB0 : 0 ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self B hB0
  have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hRh : Rᴴ = R := hRpsd.isHermitian
  have h := (hX.conjTranspose_mul_mul_same R).trace_nonneg
  rw [hRh] at h
  rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact h

lemma matAbs_of_le {ι : Type} [Fintype ι] [DecidableEq ι] (V W : Matrix ι ι ℝ)
    (hV : V.transpose = V) (hW : W.transpose = W) (hle : (W - V).PosSemidef) :
    matAbs (V - W) = W - V := by
  unfold matAbs
  have h0 : 0 ≤ W - V := Matrix.nonneg_iff_posSemidef.mpr hle
  have : (V - W).transpose * (V - W) = (W - V) * (W - V) := by
    rw [Matrix.transpose_sub, hV, hW]
    noncomm_ring
  rw [this, CFC.sqrt_mul_self (W - V) h0]

lemma t17_numeric (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x) (hsmall : 8.7 * n * x < 1) :
    x + (1 + Real.sqrt 3) / 4 * (((n * 2 : ℕ) : ℝ) *
      (2 * (2 * x + 2 * x ^ 2) / (1 - (2 * x + 2 * x ^ 2)) +
        2 * (2 * x + 2 * x ^ 2) / (1 + (2 * x + 2 * x ^ 2)))) ≤ 2 * (8.7 * n * x) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : x < 0.115 := by nlinarith
  set ζ := 2 * x + 2 * x ^ 2 with hζdef
  have hζ : ζ ≤ 2.23 * x := by nlinarith
  have hζ0 : 0 < ζ := by positivity
  have hζ1 : ζ < 0.2565 := by nlinarith
  have hs : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hF0 : 0 ≤ 2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ) := by
    have h1 : 0 ≤ 2 * ζ / (1 - ζ) := div_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 2 * ζ / (1 + ζ) := div_nonneg (by linarith) (by linarith)
    linarith
  have hζsq : ζ ^ 2 < 0.0658 := by nlinarith
  have hxz : x * ζ ^ 2 ≤ x * 0.0658 := mul_le_mul_of_nonneg_left hζsq.le hx.le
  have hfrac : 2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ) ≤ 9.56 * x := by
    rw [div_add_div _ _ (by linarith) (by linarith), div_le_iff₀ (by nlinarith)]
    nlinarith [hxz, hζ]
  have hcast : (((n * 2 : ℕ) : ℝ)) = 2 * n := by push_cast; ring
  rw [hcast]
  have key : (1 + Real.sqrt 3) * (2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ)) ≤ 2.7321 * (9.56 * x) := by
    apply mul_le_mul (by linarith) hfrac hF0 (by norm_num)
  have key2 : (1 + Real.sqrt 3) / 4 * (2 * ↑n * (2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ))) =
      ↑n / 2 * ((1 + Real.sqrt 3) * (2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ))) := by ring
  rw [key2]
  have key3 : ↑n / 2 * ((1 + Real.sqrt 3) * (2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ))) ≤
      ↑n / 2 * (2.7321 * (9.56 * x)) :=
    mul_le_mul_of_nonneg_left key (by positivity)
  nlinarith

theorem t17_part1 (n : ℕ) (hn : 1 ≤ n) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ.coefficients (fockTranspose ρ.coefficients)) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) (hN : 1 ≤ N)
    (hz : zeta (chi (2 * n) δ) N < 1) :
    WithProbAtLeast (Measure.pi fun _ : Fin N => μ.map (fun y => Real.sqrt 2 • y)) (1 - δ)
      (fun r =>
        IsValidCov (transposeEstimate n δ r).2 ∧
        ∀ σ : State (Occupation (Fin n)),
          GaussianAt σ.coefficients (transposeEstimate n δ r).1 (transposeEstimate n δ r).2 →
          BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤
            ENNReal.ofReal (8.7 * n * chi (2 * n) δ / Real.sqrt N)) := by
  rw [GaussEITomo.lemma_16 n ρ m V hρ τ hτ μ hμ]
  have hVvalid := gauss_valid ρ m V hρ
  obtain ⟨hVpos, _⟩ := W70L.gauss_physical ρ m V hρ
  have hVt : V.transpose = V := hρ.1.2.1
  obtain ⟨E, hEm, hEp, hE⟩ := lemma9_full hN ((2 : ℝ) • m) V hVpos δ hδ0 hδ1
  refine ⟨E, hEm, hEp, fun r hr => ?_⟩
  obtain ⟨hmean, h1, h2⟩ := hE r hr
  have hχ : 0 < chi (2 * n) δ := W70L.chi_pos hn δ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  set x := chi (2 * n) δ / Real.sqrt N with hxdef
  have hx0 : 0 < x := div_pos hχ hsN
  have hzeta : zeta (chi (2 * n) δ) N = 2 * x + 2 * x ^ 2 := by
    unfold zeta
    rw [hxdef, div_pow, hsN2]
    ring
  set ζ := zeta (chi (2 * n) δ) N with hζdef
  have hζ0 : 0 < ζ := by rw [hzeta]; positivity
  have h1ζ : 0 < 1 - ζ := by linarith
  set Vh : OscillatorCovariance (Fin n) := (1 / (1 - ζ)) • empCov r with hVhdef
  have hVhe : (transposeEstimate n δ r).2 = Vh := rfl
  have hmhe : (transposeEstimate n δ r).1 = (1 / 2 : ℝ) • sampleMean r := rfl
  have hlow : (Vh - V).PosSemidef := by
    have heq : Vh - V = (1 / (1 - ζ)) • (empCov r - (1 - ζ) • V) := by
      rw [hVhdef, smul_sub, smul_smul]
      congr 1
      rw [div_mul_cancel₀ (1 : ℝ) h1ζ.ne', one_smul]
    rw [heq]
    exact h1.smul (by positivity)
  have hupp : (((1 + ζ) / (1 - ζ)) • V - Vh).PosSemidef := by
    have heq : ((1 + ζ) / (1 - ζ)) • V - Vh = (1 / (1 - ζ)) • ((1 + ζ) • V - empCov r) := by
      rw [hVhdef, smul_sub, smul_smul]
      congr 2
      field_simp
    rw [heq]
    exact h2.smul (by positivity)
  have hempt : (empCov r).transpose = empCov r := by
    ext a b
    simp only [Matrix.transpose_apply, empCov]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hVht : Vh.transpose = Vh := by
    rw [hVhdef, Matrix.transpose_smul, hempt]
  rw [hVhe, hmhe]
  constructor
  · refine ⟨hVht, ?_⟩
    have heq : Vh.map (fun x : ℝ => (x : ℂ)) +
        Complex.I • (Omega (Fin n)).map (fun x : ℝ => (x : ℂ)) =
        (V.map (fun x : ℝ => (x : ℂ)) + Complex.I • (Omega (Fin n)).map (fun x : ℝ => (x : ℂ))) +
          (Vh - V).map (fun x : ℝ => (x : ℂ)) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
        smul_eq_mul]
      push_cast
      ring
    rw [heq]
    exact hVvalid.2.add (psd_complexify _ hlow)
  · intro σ hσ
    by_cases hbig : 1 ≤ 8.7 * n * chi (2 * n) δ / Real.sqrt N
    · calc BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ 1 :=
            BosonicLearn.traceDist_le_one σ ρ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (8.7 * n * chi (2 * n) δ / Real.sqrt N) := ENNReal.ofReal_le_ofReal hbig
    · push Not at hbig
      have hsmall : 8.7 * n * x < 1 := by
        rw [hxdef, ← mul_div_assoc]
        exact hbig
      have h8 := (GaussEITomo.theorem_8 n).2.2 V Vh m ((1 / 2 : ℝ) • sampleMean r) ρ σ hρ hσ
      -- the mean term
      have hm2 : 2 * vnorm2 ((invSqrt V).mulVec ((1 / 2 : ℝ) • sampleMean r - m)) ≤ x := by
        have : (1 / 2 : ℝ) • sampleMean r - m = (1 / 2 : ℝ) • (sampleMean r - (2 : ℝ) • m) := by
          rw [smul_sub, smul_smul]
          norm_num
        rw [this, Matrix.mulVec_smul, vnorm2_smul]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      -- the covariance term
      have hVhpos : Vh.PosDef := by
        have : Vh = V + (Vh - V) := by abel
        rw [this]
        exact hVpos.add_posSemidef hlow
      have hVi : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hVpos.isUnit)
      have hVhi : Vh⁻¹ * Vh = 1 :=
        Matrix.nonsing_inv_mul Vh (Vh.isUnit_iff_isUnit_det.mp hVhpos.isUnit)
      have hVipsd : (V⁻¹).PosSemidef := hVpos.inv.posSemidef
      have hVhipsd : (Vh⁻¹).PosSemidef := hVhpos.inv.posSemidef
      have htr1 : ((1 : OscillatorCovariance (Fin n))).trace = ((n * 2 : ℕ) : ℝ) := by
        rw [Matrix.trace_one]
        simp
      have hT1 : (V⁻¹ * (Vh - V)).trace ≤ (2 * ζ / (1 - ζ)) * ((n * 2 : ℕ) : ℝ) := by
        have h := trace_mul_psd_nonneg _ _ hVipsd hupp
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, hVi, htr1,
          smul_eq_mul] at h
        rw [Matrix.mul_sub, Matrix.trace_sub, hVi, htr1]
        have : (2 * ζ / (1 - ζ)) = (1 + ζ) / (1 - ζ) - 1 := by field_simp; ring
        rw [this]
        linarith
      have hT2 : (Vh⁻¹ * (Vh - V)).trace ≤ (2 * ζ / (1 + ζ)) * ((n * 2 : ℕ) : ℝ) := by
        have h := trace_mul_psd_nonneg _ _ hVhipsd hupp
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, hVhi, htr1,
          smul_eq_mul] at h
        rw [Matrix.mul_sub, Matrix.trace_sub, hVhi, htr1]
        have hpos : 0 < (1 + ζ) / (1 - ζ) := by positivity
        have hge : ((1 - ζ) / (1 + ζ)) * ((n * 2 : ℕ) : ℝ) ≤ (Vh⁻¹ * V).trace := by
          have h' : ((n * 2 : ℕ) : ℝ) ≤ (1 + ζ) / (1 - ζ) * (Vh⁻¹ * V).trace := by linarith
          have e : (1 - ζ) / (1 + ζ) * ((1 + ζ) / (1 - ζ)) = 1 := by field_simp
          calc ((1 - ζ) / (1 + ζ)) * ((n * 2 : ℕ) : ℝ)
              ≤ ((1 - ζ) / (1 + ζ)) * ((1 + ζ) / (1 - ζ) * (Vh⁻¹ * V).trace) :=
                mul_le_mul_of_nonneg_left h' (by positivity)
            _ = (Vh⁻¹ * V).trace := by rw [← mul_assoc, e, one_mul]
        have : 2 * ζ / (1 + ζ) = 1 - (1 - ζ) / (1 + ζ) := by field_simp; ring
        rw [this]
        nlinarith
      have hTr : ((V⁻¹ + Vh⁻¹) * matAbs (V - Vh)).trace ≤
          ((n * 2 : ℕ) : ℝ) * (2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ)) := by
        rw [matAbs_of_le V Vh hVt hVht hlow, Matrix.add_mul, Matrix.trace_add]
        nlinarith
      have hB : 2 * vnorm2 ((invSqrt V).mulVec ((1 / 2 : ℝ) • sampleMean r - m)) +
          (1 + Real.sqrt 3) / 4 * ((V⁻¹ + Vh⁻¹) * matAbs (V - Vh)).trace ≤
          2 * (8.7 * n * x) := by
        have hnum := t17_numeric n hn x hx0 hsmall
        rw [← hzeta] at hnum
        have hs0 : 0 ≤ (1 + Real.sqrt 3) / 4 := by positivity
        have := mul_le_mul_of_nonneg_left hTr hs0
        linarith
      have hneg : traceSize (σ.coefficients - ρ.coefficients) ≤
          traceSize (ρ.coefficients - σ.coefficients) := by
        rw [show σ.coefficients - ρ.coefficients = -(ρ.coefficients - σ.coefficients) by abel]
        exact traceSize_neg_le _
      have hfin : 8.7 * n * chi (2 * n) δ / Real.sqrt N = 8.7 * n * x := by
        rw [hxdef, mul_div_assoc]
      rw [hfin]
      unfold BosonicLearn.traceDist
      apply ENNReal.div_le_of_le_mul
      calc traceSize (σ.coefficients - ρ.coefficients)
          ≤ traceSize (ρ.coefficients - σ.coefficients) := hneg
        _ ≤ _ := h8
        _ ≤ ENNReal.ofReal (2 * (8.7 * n * x)) := ENNReal.ofReal_le_ofReal hB
        _ = ENNReal.ofReal (8.7 * n * x) * 2 := by
          rw [mul_comm, ENNReal.ofReal_mul (by positivity)]
          simp

theorem t17_part2 : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ →
    δ ≤ 1 / 2 →
    ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (τ : State (Occupation (Fin n ⊕ Fin n))),
      IsGaussianUnitaryImage (beamSplitter n)
        (oscillatorTensor ρ.coefficients (fockTranspose ρ.coefficients)) τ.coefficients →
      ∀ (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)), IsHomodyneXPLaw τ.coefficients μ →
      ∀ (N : ℕ), C * n ^ 3 / ε ^ 2 * Real.log (1 / δ) ≤ N →
      WithProbAtLeast (Measure.pi fun _ : Fin N => μ.map (fun y => Real.sqrt 2 • y)) (1 - δ)
        (fun r =>
          IsValidCov (transposeEstimate n δ r).2 ∧
          ∀ σ : State (Occupation (Fin n)),
            GaussianAt σ.coefficients (transposeEstimate n δ r).1 (transposeEstimate n δ r).2 →
            BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε) := by
  refine ⟨1100, by norm_num, fun n hn ε δ hε0 hε1 hδ0 hδ12 ρ m V hρ τ hτ μ hμ N hN => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ1 : δ < 1 := by linarith
  have hlog2 : 0.6931 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  set L := Real.log (1 / δ) with hLdef
  have hL0 : 0 < L := by linarith
  have hlog2d : Real.log (2 / δ) = Real.log 2 + L := by
    rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hχsq : (chi (2 * n) δ) ^ 2 ≤ 4 * n + 8 * L := by
    unfold chi
    have ha : Real.sqrt ((2 * n : ℕ) : ℝ) ^ 2 = 2 * n := by
      rw [Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hb : Real.sqrt (2 * Real.log (2 / δ)) ^ 2 = 2 * Real.log (2 / δ) :=
      Real.sq_sqrt (by rw [hlog2d]; linarith)
    nlinarith [sq_nonneg (Real.sqrt ((2 * n : ℕ) : ℝ) - Real.sqrt (2 * Real.log (2 / δ)))]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hNbound : 1100 * (n : ℝ) ^ 3 * L ≤ ε ^ 2 * N := by
    have h := hN
    rw [div_mul_eq_mul_div, div_le_iff₀ hε2] at h
    linarith
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hNpos : (1 : ℝ) ≤ N := by
    have h1 : 1100 * 0.6931 ≤ 1100 * (n : ℝ) ^ 3 * L := by nlinarith
    have hε21 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  have hN1 : 1 ≤ N := by exact_mod_cast hNpos
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have hsN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hχ0 : 0 < chi (2 * n) δ := W70L.chi_pos hn δ
  have hkey : (8.7 * n * chi (2 * n) δ) ^ 2 ≤ (ε * Real.sqrt N) ^ 2 := by
    rw [mul_pow ε, hsN2]
    have h1 : (8.7 * n * chi (2 * n) δ) ^ 2 = 75.69 * (n : ℝ) ^ 2 * (chi (2 * n) δ) ^ 2 := by ring
    rw [h1]
    have step1 : 75.69 * (n : ℝ) ^ 2 * (chi (2 * n) δ) ^ 2 ≤ 75.69 * (n : ℝ) ^ 2 * (4 * n + 8 * L) :=
      mul_le_mul_of_nonneg_left hχsq (by positivity)
    have h3 : (n : ℝ) ^ 3 * 0.6931 ≤ (n : ℝ) ^ 3 * L :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have h4 : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right hn23 hL0.le
    have step2 : 75.69 * (n : ℝ) ^ 2 * (4 * n + 8 * L) ≤ 1100 * (n : ℝ) ^ 3 * L := by
      nlinarith
    linarith
  have hfinal : 8.7 * n * chi (2 * n) δ / Real.sqrt N ≤ ε := by
    rw [div_le_iff₀ hsN]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hkey
  have hzeta : zeta (chi (2 * n) δ) N < 1 := by
    have hx0 : 0 ≤ chi (2 * n) δ / Real.sqrt N := by positivity
    have hx : 8.7 * n * (chi (2 * n) δ / Real.sqrt N) < 1 := by
      rw [← mul_div_assoc]
      linarith
    have hx1 : chi (2 * n) δ / Real.sqrt N < 0.115 := by nlinarith
    have hz : zeta (chi (2 * n) δ) N =
        2 * (chi (2 * n) δ / Real.sqrt N) + 2 * (chi (2 * n) δ / Real.sqrt N) ^ 2 := by
      unfold zeta
      rw [div_pow, hsN2]
      ring
    rw [hz]
    nlinarith
  obtain ⟨E, hEm, hEp, hE⟩ := t17_part1 n hn ρ m V hρ τ hτ μ hμ δ hδ0 hδ1 N hN1 hzeta
  exact ⟨E, hEm, hEp, fun r hr => ⟨(hE r hr).1,
    fun σ hσ => ((hE r hr).2 σ hσ).trans (ENNReal.ofReal_le_ofReal hfinal)⟩⟩

end

end W70T

end T17sec

-- T10

section T10sec

open Matrix
open scoped Matrix MatrixOrder ComplexOrder ENNReal Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Dependency50.P33 (traceSize)

namespace W70Q

noncomputable section

lemma symm_dot {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.transpose = A) (u v : ι → ℝ) :
    dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

lemma posDef_t {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.PosDef) : A.transpose = A := by
  have h := hA.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Inverse is antitone on positive definite matrices (quadratic-form version). -/
lemma inv_quad_anti {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (hA : A.PosDef)
    (hB : B.PosDef) (h : A ≤ B) (w : ι → ℝ) :
    dotProduct w (B⁻¹.mulVec w) ≤ dotProduct w (A⁻¹.mulVec w) := by
  have hAt := posDef_t A hA
  have hBt := posDef_t B hB
  have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hBi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB.isUnit)
  set u := B⁻¹.mulVec w with hu
  set v := A⁻¹.mulVec w with hv
  have hAv : A.mulVec v = w := by rw [hv, Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec]
  have hBu : B.mulVec u = w := by rw [hu, Matrix.mulVec_mulVec, hBi, Matrix.one_mulVec]
  have h0 := hA.posSemidef.dotProduct_mulVec_nonneg (u - v)
  rw [star_trivial] at h0
  have hle := (le_iff.mp h).dotProduct_mulVec_nonneg u
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hBu] at hle
  have hexp : dotProduct (u - v) (A.mulVec (u - v)) =
      dotProduct u (A.mulVec u) - 2 * dotProduct u w + dotProduct v w := by
    rw [Matrix.mulVec_sub, hAv, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      symm_dot A hAt v u, hAv]
    ring
  rw [hexp] at h0
  have e1 : dotProduct u w = dotProduct w u := dotProduct_comm _ _
  have e2 : dotProduct v w = dotProduct w v := dotProduct_comm _ _
  rw [e1, e2] at h0
  rw [dotProduct_comm u w] at hle
  linarith

lemma inv_antitone {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (hA : A.PosDef)
    (hB : B.PosDef) (h : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  apply le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · show Matrix.conjTranspose (A⁻¹ - B⁻¹) = A⁻¹ - B⁻¹
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv, posDef_t A hA, posDef_t B hB]
  · intro w
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    linarith [inv_quad_anti A B hA hB h w]

lemma vnorm2_sq_dot {ι : Type} [Fintype ι] (v : ι → ℝ) : vnorm2 v ^ 2 = dotProduct v v := by
  unfold vnorm2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg (v a)))]
  simp [dotProduct, sq]

lemma vnorm2_invSqrt_sq {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (w : ι → ℝ) : vnorm2 ((invSqrt A).mulVec w) ^ 2 = dotProduct w (A⁻¹.mulVec w) := by
  rw [vnorm2_sq_dot]
  have hA0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef
  have hRpsd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hRt : (CFC.sqrt A).transpose = CFC.sqrt A := by
    have h := hRpsd.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hBt : (invSqrt A).transpose = invSqrt A := by
    unfold invSqrt
    rw [Matrix.transpose_nonsing_inv, hRt]
  have hBB : invSqrt A * invSqrt A = A⁻¹ := by
    unfold invSqrt
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self A hA0]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt, Matrix.mulVec_mulVec, hBB,
    dotProduct_comm]

lemma opNorm_inv_le_trace {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ)
    (hV : V.PosDef) : AgnGaussTomo.opNorm V⁻¹ ≤ (V⁻¹).trace := by
  let u := hV.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star u)
  obtain ⟨e', a, ha, hA', hi, hn, hp⟩ := W70L.inverse_coordinates V hV
  -- trace is invariant under the unitary conjugation used there; recompute with `e`
  have hdiag : e V = diagonal hV.isHermitian.eigenvalues := by
    simpa [e, u] using hV.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hpos : ∀ i, 0 < hV.isHermitian.eigenvalues i := hV.eigenvalues_pos
  have hL : e V * e V⁻¹ = 1 := by
    rw [← map_mul, V.mul_nonsing_inv (V.isUnit_iff_isUnit_det.mp hV.isUnit), map_one]
  have hR : e V * diagonal (fun i => (hV.isHermitian.eigenvalues i)⁻¹) = 1 := by
    rw [hdiag, diagonal_mul_diagonal]; simp [(hpos _).ne']
  have hinv : e V⁻¹ = diagonal (fun i => (hV.isHermitian.eigenvalues i)⁻¹) :=
    Matrix.right_inv_eq_right_inv hL hR
  have hnorm : AgnGaussTomo.opNorm (e V⁻¹) = AgnGaussTomo.opNorm V⁻¹ := by
    change ‖e V⁻¹‖ = ‖V⁻¹‖
    simp only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have htr : (e V⁻¹).trace = (V⁻¹).trace := by
    simp only [e, Unitary.conjStarAlgAut_apply]
    rw [Matrix.trace_mul_cycle]
    have : (u : Matrix ι ι ℝ) * star (u : Matrix ι ι ℝ) = 1 :=
      Unitary.mul_star_self_of_mem u.prop
    simp only [Unitary.coe_star, star_star, this, Matrix.one_mul]
  rw [← hnorm, ← htr, hinv]
  change ‖diagonal (fun i => (hV.isHermitian.eigenvalues i)⁻¹)‖ ≤ _
  rw [l2_opNorm_diagonal, Matrix.trace_diagonal]
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => (inv_pos.mpr (hpos i)).le))]
  intro i
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos i))]
  exact Finset.single_le_sum (f := fun j => (hV.isHermitian.eigenvalues j)⁻¹)
    (fun j _ => (inv_pos.mpr (hpos j)).le) (Finset.mem_univ i)

lemma t10_numeric (y x : ℝ) (hy : 2 ≤ y) (hx : 0 < x) (hsmall : 4.3 * y * x < 1) :
    0.75 * y * x + (1 + Real.sqrt 3) / 4 * (y * (2 * (2 * x + 2 * x ^ 2) / (1 - (2 * x + 2 * x ^ 2))) +
      y * (2 * (2 * x + 2 * x ^ 2) / (1 + (2 * x + 2 * x ^ 2)))) ≤ 2 * (4.3 * y * x) := by
  have hx1 : x < 0.11628 := by nlinarith
  set ζ := 2 * x + 2 * x ^ 2 with hζdef
  have hζ : ζ ≤ 2.2326 * x := by nlinarith
  have hζ0 : 0 < ζ := by positivity
  have hζ1 : ζ < 0.2597 := by nlinarith
  have hs : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hζsq : ζ ^ 2 < 0.0675 := by nlinarith
  have hxz : x * ζ ^ 2 ≤ x * 0.0675 := mul_le_mul_of_nonneg_left hζsq.le hx.le
  have hF0 : 0 ≤ 2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ) := by
    have h1 : 0 ≤ 2 * ζ / (1 - ζ) := div_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 2 * ζ / (1 + ζ) := div_nonneg (by linarith) (by linarith)
    linarith
  have hfrac : 2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ) ≤ 9.58 * x := by
    rw [div_add_div _ _ (by linarith) (by linarith), div_le_iff₀ (by nlinarith)]
    nlinarith [hxz, hζ]
  have key : (1 + Real.sqrt 3) * (2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ)) ≤ 2.7321 * (9.58 * x) :=
    mul_le_mul (by linarith) hfrac hF0 (by norm_num)
  have key2 : (1 + Real.sqrt 3) / 4 * (y * (2 * ζ / (1 - ζ)) + y * (2 * ζ / (1 + ζ))) =
      y / 4 * ((1 + Real.sqrt 3) * (2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ))) := by ring
  rw [key2]
  have key3 : y / 4 * ((1 + Real.sqrt 3) * (2 * ζ / (1 - ζ) + 2 * ζ / (1 + ζ))) ≤
      y / 4 * (2.7321 * (9.58 * x)) :=
    mul_le_mul_of_nonneg_left key (by positivity)
  nlinarith

set_option maxHeartbeats 800000 in
theorem t10_part1 (n : ℕ) (hn : 1 ≤ n) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ)
    (hN : 1 ≤ N) (hz : zeta (chi (2 * n) δ) N < 1) :
    WithProbAtLeast (Measure.pi fun _ : Fin N => hetLaw ρ.coefficients) (1 - δ) (fun r =>
      IsValidCov (hetEstimate n δ r).2 ∧
      ∀ σ : State (Occupation (Fin n)),
        GaussianAt σ.coefficients (hetEstimate n δ r).1 (hetEstimate n δ r).2 →
        BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤
          ENNReal.ofReal (4.3 * (2 * n + (V⁻¹).trace) *
            (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ))) / Real.sqrt N)) := by
  obtain ⟨hVpos, _⟩ := W70L.gauss_physical ρ m V hρ
  have hVvalid := W70T.gauss_valid ρ m V hρ
  have hVt : V.transpose = V := hρ.1.2.1
  have hCpos : ((1 / 2 : ℝ) • (V + 1)).PosDef :=
    (hVpos.add Matrix.PosDef.one).smul (by norm_num : (0 : ℝ) < 1 / 2)
  rw [W70L.hetLaw_gauss ρ m V hρ hVpos]
  obtain ⟨E, hEm, hEp, hE⟩ := W70T.lemma9_full hN m ((1 / 2 : ℝ) • (V + 1)) hCpos δ hδ0 hδ1
  refine ⟨E, hEm, hEp, fun r hr => ?_⟩
  obtain ⟨hmean, h1, h2⟩ := hE r hr
  have hχ : 0 < chi (2 * n) δ := W70L.chi_pos hn δ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  set x := chi (2 * n) δ / Real.sqrt N with hxdef
  have hx0 : 0 < x := div_pos hχ hsN
  have hzeta : zeta (chi (2 * n) δ) N = 2 * x + 2 * x ^ 2 := by
    unfold zeta
    rw [hxdef, div_pow, hsN2]
    ring
  set ζ := zeta (chi (2 * n) δ) N with hζdef
  have hζ0 : 0 < ζ := by rw [hzeta]; positivity
  have h1ζ : 0 < 1 - ζ := by linarith
  set Vh : OscillatorCovariance (Fin n) := (2 / (1 - ζ)) • empCov r - 1 with hVhdef
  have hVhe : (hetEstimate n δ r).2 = Vh := rfl
  have hmhe : (hetEstimate n δ r).1 = sampleMean r := rfl
  have hlow : (Vh - V).PosSemidef := by
    have heq : Vh - V = (2 / (1 - ζ)) • (empCov r - (1 - ζ) • ((1 / 2 : ℝ) • (V + 1))) := by
      rw [hVhdef]
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact h1.smul (by positivity)
  set c := 2 * ζ / (1 - ζ) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hup : (c • (V + 1) - (Vh - V)).PosSemidef := by
    have heq : c • (V + 1) - (Vh - V) =
        (2 / (1 - ζ)) • ((1 + ζ) • ((1 / 2 : ℝ) • (V + 1)) - empCov r) := by
      rw [hVhdef, hcdef]
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact h2.smul (by positivity)
  have hempt : (empCov r).transpose = empCov r := by
    ext a b
    simp only [Matrix.transpose_apply, empCov]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hVht : Vh.transpose = Vh := by
    rw [hVhdef, Matrix.transpose_sub, Matrix.transpose_smul, hempt, Matrix.transpose_one]
  rw [hVhe, hmhe]
  constructor
  · refine ⟨hVht, ?_⟩
    have heq : Vh.map (fun x : ℝ => (x : ℂ)) +
        Complex.I • (Omega (Fin n)).map (fun x : ℝ => (x : ℂ)) =
        (V.map (fun x : ℝ => (x : ℂ)) + Complex.I • (Omega (Fin n)).map (fun x : ℝ => (x : ℂ))) +
          (Vh - V).map (fun x : ℝ => (x : ℂ)) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
        smul_eq_mul]
      push_cast
      ring
    rw [heq]
    exact hVvalid.2.add (W70T.psd_complexify _ hlow)
  · intro σ hσ
    set T := (V⁻¹).trace with hTdef
    have hVipsd : (V⁻¹).PosSemidef := hVpos.inv.posSemidef
    have hT0 : 0 ≤ T := hVipsd.trace_nonneg
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hy : 2 ≤ 2 * (n : ℝ) + T := by linarith
    have hsq : Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)) = chi (2 * n) δ := by
      unfold chi
      push_cast
      ring
    have hfin : 4.3 * (2 * n + T) * (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ))) /
        Real.sqrt N = 4.3 * (2 * n + T) * x := by
      rw [hsq, hxdef, mul_div_assoc]
    rw [hfin]
    by_cases hbig : 1 ≤ 4.3 * (2 * n + T) * x
    · calc BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ 1 :=
            BosonicLearn.traceDist_le_one σ ρ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (4.3 * (2 * n + T) * x) := ENNReal.ofReal_le_ofReal hbig
    · push Not at hbig
      have h8 := (GaussEITomo.theorem_8 n).2.2 V Vh m (sampleMean r) ρ σ hρ hσ
      -- the mean term
      set a := AgnGaussTomo.opNorm V⁻¹ with hadef
      have ha0 : 0 ≤ a := norm_nonneg _
      have haT : a ≤ T := opNorm_inv_le_trace V hVpos
      set w := sampleMean r - m with hwdef
      have hV1pos : (V + 1).PosDef := hVpos.add Matrix.PosDef.one
      have hKpos : ((1 / (1 + a)) • (V + 1)).PosDef := hV1pos.smul (by positivity)
      have hKle : (1 / (1 + a)) • (V + 1) ≤ V := by
        apply le_iff.mpr
        have hId := W70L.identity_le_invNorm_smul V hVpos
        have heq : V - (1 / (1 + a)) • (V + 1) = (1 / (1 + a)) • (a • V - 1) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          field_simp
          ring
        rw [heq]
        exact (le_iff.mp hId).smul (by positivity)
      have hKinv : ((1 / (1 + a)) • (V + 1))⁻¹ = (1 + a) • (V + 1)⁻¹ := by
        apply Matrix.inv_eq_left_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.nonsing_inv_mul (V + 1) ((V + 1).isUnit_iff_isUnit_det.mp hV1pos.isUnit)]
        field_simp
        simp
      have hCinv : ((1 / 2 : ℝ) • (V + 1))⁻¹ = (2 : ℝ) • (V + 1)⁻¹ := by
        apply Matrix.inv_eq_left_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.nonsing_inv_mul (V + 1) ((V + 1).isUnit_iff_isUnit_det.mp hV1pos.isUnit)]
        norm_num
      have hq1 := vnorm2_invSqrt_sq V hVpos w
      have hq2 := vnorm2_invSqrt_sq ((1 / 2 : ℝ) • (V + 1)) hCpos w
      have hanti := inv_quad_anti _ _ hKpos hVpos hKle w
      rw [hKinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hanti
      rw [hCinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hq2
      have hmean2 : vnorm2 ((invSqrt ((1 / 2 : ℝ) • (V + 1))).mulVec w) ^ 2 ≤ x ^ 2 := by
        have h0 : 0 ≤ vnorm2 ((invSqrt ((1 / 2 : ℝ) • (V + 1))).mulVec w) := Real.sqrt_nonneg _
        nlinarith
      have hmV : vnorm2 ((invSqrt V).mulVec w) ^ 2 ≤ ((1 + a) / 2) * x ^ 2 := by
        rw [hq1]
        rw [hq2] at hmean2
        nlinarith
      have hmV' : vnorm2 ((invSqrt V).mulVec w) ≤ (3 + a) / 4 * x := by
        have h0 : 0 ≤ vnorm2 ((invSqrt V).mulVec w) := Real.sqrt_nonneg _
        have hamgm : ((1 + a) / 2) ≤ ((3 + a) / 4) ^ 2 := by nlinarith [sq_nonneg ((a - 1) / 4)]
        have : vnorm2 ((invSqrt V).mulVec w) ^ 2 ≤ ((3 + a) / 4 * x) ^ 2 := by
          calc vnorm2 ((invSqrt V).mulVec w) ^ 2 ≤ ((1 + a) / 2) * x ^ 2 := hmV
            _ ≤ ((3 + a) / 4) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hamgm (sq_nonneg x)
            _ = ((3 + a) / 4 * x) ^ 2 := by ring
        exact (sq_le_sq₀ h0 (by positivity)).mp this
      -- the covariance term
      have hVhpos : Vh.PosDef := by
        have : Vh = V + (Vh - V) := by abel
        rw [this]
        exact hVpos.add_posSemidef hlow
      have hVi : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hVpos.isUnit)
      have hVhi : Vh⁻¹ * Vh = 1 :=
        Matrix.nonsing_inv_mul Vh (Vh.isUnit_iff_isUnit_det.mp hVhpos.isUnit)
      have hVhipsd : (Vh⁻¹).PosSemidef := hVhpos.inv.posSemidef
      have htr1 : ((1 : OscillatorCovariance (Fin n))).trace = 2 * (n : ℝ) := by
        rw [Matrix.trace_one]
        simp
        ring
      have hT1 : (V⁻¹ * (Vh - V)).trace ≤ c * (2 * n + T) := by
        have h := W70T.trace_mul_psd_nonneg _ _ hVipsd hup
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add,
          Matrix.trace_add, hVi, htr1, Matrix.mul_one, smul_eq_mul] at h
        linarith
      have hQ : (Vh⁻¹).trace ≤ T := by
        have hle := inv_antitone V Vh hVpos hVhpos (le_iff.mpr hlow)
        have := (le_iff.mp hle).trace_nonneg
        rw [Matrix.trace_sub] at this
        linarith
      have hT2 : (Vh⁻¹ * (Vh - V)).trace ≤ (2 * ζ / (1 + ζ)) * (2 * n + T) := by
        have h := W70T.trace_mul_psd_nonneg _ _ hVhipsd hup
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add,
          Matrix.trace_add, Matrix.mul_one, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
          hVhi, htr1] at h
        rw [Matrix.mul_sub, Matrix.trace_sub, hVhi, htr1]
        have hc1 : 0 < 1 + c := by linarith
        have hcq : c * (Vh⁻¹).trace ≤ c * T := mul_le_mul_of_nonneg_left hQ hc0
        have hmain : (1 + c) * (2 * n - (Vh⁻¹ * V).trace) ≤ c * (2 * n + T) := by
          have e1 : (1 + c) * (2 * n - (Vh⁻¹ * V).trace) =
              2 * n + c * (2 * n) - (Vh⁻¹ * V).trace - c * (Vh⁻¹ * V).trace := by ring
          have e2 : c * ((Vh⁻¹ * V).trace + (Vh⁻¹).trace) =
              c * (Vh⁻¹ * V).trace + c * (Vh⁻¹).trace := by ring
          have e3 : c * (2 * n + T) = c * (2 * n) + c * T := by ring
          rw [e1, e3]
          rw [e2] at h
          linarith
        have hcc : c / (1 + c) = 2 * ζ / (1 + ζ) := by
          rw [hcdef]
          field_simp
          ring
        rw [← hcc, div_mul_eq_mul_div, le_div_iff₀ hc1]
        linarith
      have hTr : ((V⁻¹ + Vh⁻¹) * matAbs (V - Vh)).trace ≤
          (2 * n + T) * (2 * ζ / (1 - ζ)) + (2 * n + T) * (2 * ζ / (1 + ζ)) := by
        rw [W70T.matAbs_of_le V Vh hVt hVht hlow, Matrix.add_mul, Matrix.trace_add]
        rw [hcdef] at hT1
        have e1 : 2 * ζ / (1 - ζ) * (2 * n + T) = (2 * n + T) * (2 * ζ / (1 - ζ)) := by ring
        have e2 : 2 * ζ / (1 + ζ) * (2 * n + T) = (2 * n + T) * (2 * ζ / (1 + ζ)) := by ring
        rw [e1] at hT1
        rw [e2] at hT2
        linarith
      have hB : 2 * vnorm2 ((invSqrt V).mulVec (sampleMean r - m)) +
          (1 + Real.sqrt 3) / 4 * ((V⁻¹ + Vh⁻¹) * matAbs (V - Vh)).trace ≤
          2 * (4.3 * (2 * n + T) * x) := by
        have hnum := t10_numeric (2 * n + T) x hy hx0 hbig
        rw [← hzeta] at hnum
        have hs0 : 0 ≤ (1 + Real.sqrt 3) / 4 := by positivity
        have := mul_le_mul_of_nonneg_left hTr hs0
        have hmean3 : 2 * vnorm2 ((invSqrt V).mulVec (sampleMean r - m)) ≤ 0.75 * (2 * n + T) * x := by
          have : (3 + a) / 4 * x ≤ 0.375 * (2 * n + T) * x := by
            apply mul_le_mul_of_nonneg_right _ hx0.le
            linarith
          linarith
        linarith
      have hneg : traceSize (σ.coefficients - ρ.coefficients) ≤
          traceSize (ρ.coefficients - σ.coefficients) := by
        rw [show σ.coefficients - ρ.coefficients = -(ρ.coefficients - σ.coefficients) by abel]
        exact W70T.traceSize_neg_le _
      unfold BosonicLearn.traceDist
      apply ENNReal.div_le_of_le_mul
      calc traceSize (σ.coefficients - ρ.coefficients)
          ≤ traceSize (ρ.coefficients - σ.coefficients) := hneg
        _ ≤ _ := h8
        _ ≤ ENNReal.ofReal (2 * (4.3 * (2 * n + T) * x)) := ENNReal.ofReal_le_ofReal hB
        _ = ENNReal.ofReal (4.3 * (2 * n + T) * x) * 2 := by
          rw [mul_comm, ENNReal.ofReal_mul (by positivity)]
          simp

theorem t10_part2 (n : ℕ) (hn : 1 ≤ n) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (N : ℕ)
    (hN : ((4.3 / ε) * (2 * n + (V⁻¹).trace) *
          (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)))) ^ 2 < N) :
    WithProbAtLeast (Measure.pi fun _ : Fin N => hetLaw ρ.coefficients) (1 - δ) (fun r =>
      IsValidCov (hetEstimate n δ r).2 ∧
      ∀ σ : State (Occupation (Fin n)),
        GaussianAt σ.coefficients (hetEstimate n δ r).1 (hetEstimate n δ r).2 →
        BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε) := by
  obtain ⟨hVpos, _⟩ := W70L.gauss_physical ρ m V hρ
  have hT0 : 0 ≤ (V⁻¹).trace := hVpos.inv.posSemidef.trace_nonneg
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)) = chi (2 * n) δ := by
    unfold chi
    push_cast
    ring
  rw [hsq] at hN
  have hχ : 0 < chi (2 * n) δ := W70L.chi_pos hn δ
  set y := 2 * (n : ℝ) + (V⁻¹).trace with hydef
  have hy : 2 ≤ y := by linarith
  have hK0 : 0 < (4.3 / ε) * y * chi (2 * n) δ := by positivity
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hN
  have hN1 : 1 ≤ N := by
    have : (0 : ℕ) < N := by exact_mod_cast hNpos
    omega
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hKlt : (4.3 / ε) * y * chi (2 * n) δ < Real.sqrt N := by
    rw [← hsN2] at hN
    exact (sq_lt_sq₀ hK0.le hsN.le).mp hN
  have hbound : 4.3 * y * chi (2 * n) δ / Real.sqrt N < ε := by
    rw [div_lt_iff₀ hsN]
    have : (4.3 / ε) * y * chi (2 * n) δ = (4.3 * y * chi (2 * n) δ) / ε := by ring
    rw [this, div_lt_iff₀ hε0] at hKlt
    linarith
  have hzeta : zeta (chi (2 * n) δ) N < 1 := by
    have hx0 : 0 ≤ chi (2 * n) δ / Real.sqrt N := by positivity
    have hx : 4.3 * y * (chi (2 * n) δ / Real.sqrt N) < 1 := by
      rw [← mul_div_assoc]
      linarith
    have hx1 : chi (2 * n) δ / Real.sqrt N < 0.11628 := by nlinarith
    have hz : zeta (chi (2 * n) δ) N =
        2 * (chi (2 * n) δ / Real.sqrt N) + 2 * (chi (2 * n) δ / Real.sqrt N) ^ 2 := by
      unfold zeta
      rw [div_pow, hsN2]
      ring
    rw [hz]
    nlinarith
  obtain ⟨E, hEm, hEp, hE⟩ := t10_part1 n hn ρ m V hρ δ hδ0 hδ1 N hN1 hzeta
  refine ⟨E, hEm, hEp, fun r hr => ⟨(hE r hr).1, fun σ hσ => ?_⟩⟩
  refine ((hE r hr).2 σ hσ).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hsq]
  exact hbound.le

theorem t10_part3 : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ →
    δ ≤ 1 / 2 →
    ∀ (V : OscillatorCovariance (Fin n)) (m : InterleavedQuadrature (Fin n) → ℝ), IsValidCov V →
      ((4.3 / ε) * (2 * n + (V⁻¹).trace) *
          (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)))) ^ 2 ≤
        C * n * meanEnergy V m ^ 2 * Real.log (1 / δ) / ε ^ 2 := by
  refine ⟨16600, by norm_num, fun n hn ε δ hε0 hε1 hδ0 hδ12 V m hV => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hVpos := W70L.valid_posDef V hV
  have hunc := W70L.valid_unc V hV
  have hVt : V.transpose = V := hV.1
  have hVi : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (V.isUnit_iff_isUnit_det.mp hVpos.isUnit)
  have hVi' : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hVpos.isUnit)
  have htr1 : ((1 : OscillatorCovariance (Fin n))).trace = 2 * (n : ℝ) := by
    rw [Matrix.trace_one]
    simp
    ring
  -- Tr V⁻¹ ≤ Tr V
  have hTV : (V⁻¹).trace ≤ V.trace := by
    have h := (le_iff.mp hunc).trace_nonneg
    rw [Matrix.trace_sub] at h
    have hOO : Omega (Fin n) * (Omega (Fin n))ᵀ = 1 := by
      rw [W70L.omega_t, Matrix.mul_neg, W70L.omega_sq, neg_neg]
    have : ((Omega (Fin n))ᵀ * V * Omega (Fin n)).trace = V.trace := by
      rw [Matrix.trace_mul_cycle, hOO, Matrix.one_mul]
    linarith
  -- 2n ≤ Tr V
  have h2n : 2 * (n : ℝ) ≤ V.trace := by
    have hX := hVpos.inv.posSemidef.conjTranspose_mul_mul_same (V - 1)
    have hXt := hX.trace_nonneg
    have hct : (V - 1)ᴴ = V - 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, hVt,
        Matrix.transpose_one]
    rw [hct] at hXt
    have hexp : (V - 1) * V⁻¹ * (V - 1) = V - 2 • (1 : OscillatorCovariance (Fin n)) + V⁻¹ := by
      calc (V - 1) * V⁻¹ * (V - 1) = V * V⁻¹ * V - V * V⁻¹ - V⁻¹ * V + V⁻¹ := by noncomm_ring
        _ = V - 2 • (1 : OscillatorCovariance (Fin n)) + V⁻¹ := by
          rw [hVi, hVi', Matrix.one_mul]
          abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, htr1, two_nsmul] at hXt
    linarith
  -- bounds on the energy and on χ
  set E := meanEnergy V m with hEdef
  have hE : V.trace / 4 ≤ E := by
    rw [hEdef]
    unfold meanEnergy
    have : 0 ≤ (∑ a, m a ^ 2) / 2 := by positivity
    linarith
  set y := 2 * (n : ℝ) + (V⁻¹).trace with hydef
  have hT0 : 0 ≤ (V⁻¹).trace := hVpos.inv.posSemidef.trace_nonneg
  have hy0 : 0 ≤ y := by linarith
  have hy8 : y ≤ 8 * E := by linarith
  have hy2 : y ^ 2 ≤ 64 * E ^ 2 := by nlinarith
  have hlog2 : 0.6931 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  set L := Real.log (1 / δ) with hLdef
  have hL0 : 0 < L := by linarith
  have hlog2d : Real.log (2 / δ) = Real.log 2 + L := by
    rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hχsq : (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ))) ^ 2 ≤ 14 * n * L := by
    have ha : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
    have hb : Real.sqrt (2 * Real.log (2 / δ)) ^ 2 = 2 * Real.log (2 / δ) :=
      Real.sq_sqrt (by rw [hlog2d]; linarith)
    have hab : (Real.sqrt (2 * (n : ℝ)) + Real.sqrt (2 * Real.log (2 / δ))) ^ 2 ≤
        4 * n + 4 * Real.log (2 / δ) := by
      nlinarith [sq_nonneg (Real.sqrt (2 * (n : ℝ)) - Real.sqrt (2 * Real.log (2 / δ)))]
    have h3 : (n : ℝ) * 0.6931 ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : L ≤ n * L := by nlinarith
    rw [hlog2d] at hab
    nlinarith
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [le_div_iff₀ hε2]
  have hlhs : ((4.3 / ε) * y * (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)))) ^ 2 * ε ^ 2 =
      18.49 * y ^ 2 * (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ))) ^ 2 := by
    field_simp
    ring
  rw [hlhs]
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have step1 : 18.49 * y ^ 2 * (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ))) ^ 2 ≤
      18.49 * (64 * E ^ 2) * (14 * n * L) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hy2 (by norm_num)) hχsq (sq_nonneg _)
    positivity
  have step2 : 18.49 * (64 * E ^ 2) * (14 * n * L) ≤ 16600 * n * E ^ 2 * L := by
    have : 0 ≤ (n : ℝ) * E ^ 2 * L := by positivity
    nlinarith
  linarith

end

end W70Q

end T10sec

theorem solution :
    (∀ (n : ℕ), 1 ≤ n → ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (N : ℕ), 1 ≤ N → zeta (chi (2 * n) δ) N < 1 →
      WithProbAtLeast (Measure.pi fun _ : Fin N => hetLaw ρ.coefficients) (1 - δ) (fun r =>
        IsValidCov (hetEstimate n δ r).2 ∧
        ∀ σ : State (Occupation (Fin n)),
          GaussianAt σ.coefficients (hetEstimate n δ r).1 (hetEstimate n δ r).2 →
          BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤
            ENNReal.ofReal (4.3 * (2 * n + (V⁻¹).trace) *
              (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ))) / Real.sqrt N))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ (N : ℕ),
      ((4.3 / ε) * (2 * n + (V⁻¹).trace) *
          (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)))) ^ 2 < N →
      WithProbAtLeast (Measure.pi fun _ : Fin N => hetLaw ρ.coefficients) (1 - δ) (fun r =>
        IsValidCov (hetEstimate n δ r).2 ∧
        ∀ σ : State (Occupation (Fin n)),
          GaussianAt σ.coefficients (hetEstimate n δ r).1 (hetEstimate n δ r).2 →
          BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 2 →
      ∀ (V : OscillatorCovariance (Fin n)) (m : InterleavedQuadrature (Fin n) → ℝ), IsValidCov V →
      ((4.3 / ε) * (2 * n + (V⁻¹).trace) *
          (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)))) ^ 2 ≤
        C * n * meanEnergy V m ^ 2 * Real.log (1 / δ) / ε ^ 2) :=
  ⟨fun n hn ρ m V hρ δ hδ0 hδ1 N hN hz => W70Q.t10_part1 n hn ρ m V hρ δ hδ0 hδ1 N hN hz,
    fun n hn ρ m V hρ ε δ hε0 hε1 hδ0 hδ1 N hN =>
      W70Q.t10_part2 n hn ρ m V hρ ε δ hε0 hε1 hδ0 hδ1 N hN,
    W70Q.t10_part3⟩
