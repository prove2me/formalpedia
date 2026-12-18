-- Prove2me | solution 1 for GaussEITomo.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:54:53.248265+00:00
-- url     : https://prove2.me/submissions/c50328da-62ae-4a53-b3e7-2c17eb213050

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling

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



end W70

theorem solution (n : ℕ) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V)
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ.coefficients (fockTranspose ρ.coefficients)) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ) :
    μ.map (fun y => Real.sqrt 2 • y) = gaussLaw ((2 : ℝ) • m) V := by
  have hV : V.transpose = V := hρ.1.2.1
  have hZt : (zflip (Fin n)).transpose = zflip (Fin n) := Matrix.diagonal_transpose _
  have hV2 : (zflip (Fin n) * V * zflip (Fin n)).transpose = zflip (Fin n) * V * zflip (Fin n) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hV, hZt, Matrix.mul_assoc]
  have main := W70.lemma5_main ρ.coefficients (fockTranspose ρ.coefficients) m
    ((zflip (Fin n)).mulVec m) V (zflip (Fin n) * V * zflip (Fin n))
    hρ.1.2.2.1 (W70.summ_transpose ρ hρ.1.2.2.1) hV hV2 hρ.2
    (W70.char_transpose_gauss ρ m V hρ.2) τ.coefficients hτ μ hμ
  have hzz : zflip (Fin n) * zflip (Fin n) = 1 := by
    rw [zflip, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    split_ifs <;> norm_num
  have hV3 : zflip (Fin n) * (zflip (Fin n) * V * zflip (Fin n)) * zflip (Fin n) = V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hzz, Matrix.one_mul, Matrix.mul_assoc, hzz,
      Matrix.mul_one]
  rw [main, Matrix.mulVec_mulVec, hzz, Matrix.one_mulVec, hV3, ← two_smul ℝ m, ← two_smul ℝ V,
    smul_smul]
  norm_num
