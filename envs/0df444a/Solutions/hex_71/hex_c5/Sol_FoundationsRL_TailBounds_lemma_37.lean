-- Prove2me | solution 1 for FoundationsRL.TailBounds.lemma_37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:50:20.799245+00:00
-- url     : https://prove2.me/submissions/b0f748ab-ecd3-481a-87cc-32531bf1c8be

import Mathlib
import Definitions.hex_89.hex_5a.Def_FoundationsRL_DECLower_hellingerSq
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace L37Aux

/-- Squared Hellinger distance computed against any dominating σ-finite measure. -/
lemma hellingerSq_eq_of_ac {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ] (hμ : μ ≪ ρ) (hν : ν ≪ ρ) :
    FoundationsRL.DECLower.hellingerSq μ ν =
      ∫⁻ x, ENNReal.ofReal ((Real.sqrt (μ.rnDeriv ρ x).toReal
        - Real.sqrt (ν.rnDeriv ρ x).toReal) ^ 2) ∂ρ := by
  unfold FoundationsRL.DECLower.hellingerSq
  have hs : μ + ν ≪ ρ := hμ.add_left hν
  have h1 : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have h2 : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [← lintegral_rnDeriv_mul hs (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := ρ) h1, Measure.rnDeriv_mul_rnDeriv (κ := ρ) h2,
    Measure.rnDeriv_lt_top (μ + ν) ρ] with x hx1 hx2 hx3
  rw [← hx1, ← hx2]
  simp only [Pi.mul_apply, ENNReal.toReal_mul]
  rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
  have : (Real.sqrt (μ.rnDeriv (μ + ν) x).toReal * Real.sqrt ((μ + ν).rnDeriv ρ x).toReal -
      Real.sqrt (ν.rnDeriv (μ + ν) x).toReal * Real.sqrt ((μ + ν).rnDeriv ρ x).toReal) ^ 2 =
      ((μ + ν).rnDeriv ρ x).toReal * (Real.sqrt (μ.rnDeriv (μ + ν) x).toReal -
        Real.sqrt (ν.rnDeriv (μ + ν) x).toReal) ^ 2 := by
    rw [← sub_mul, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
  rw [this, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx3.ne]

/-- The per-point inequality. -/
lemma perx {β : Type*} [MeasurableSpace β] (ν : Measure β) (a b : β → ℝ)
    (ha : Measurable a) (hb : Measurable b) (ha0 : ∀ y, 0 ≤ a y) (hb0 : ∀ y, 0 ≤ b y)
    (hA : ∫⁻ y, ENNReal.ofReal (a y) ∂ν = 1) (hB : ∫⁻ y, ENNReal.ofReal (b y) ∂ν = 1)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ENNReal.ofReal p * ∫⁻ y, ENNReal.ofReal ((Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) ∂ν ≤
      4 * ∫⁻ y, ENNReal.ofReal ((Real.sqrt (p * a y) - Real.sqrt (q * b y)) ^ 2) ∂ν := by
  set s := Real.sqrt p
  set t := Real.sqrt q
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hss : s ^ 2 = p := Real.sq_sqrt hp
  have htt : t ^ 2 = q := Real.sq_sqrt hq
  have hpa : ∀ y, Real.sqrt (p * a y) = s * Real.sqrt (a y) := fun y => Real.sqrt_mul hp _
  have hqb : ∀ y, Real.sqrt (q * b y) = t * Real.sqrt (b y) := fun y => Real.sqrt_mul hq _
  set J := ∫⁻ y, ENNReal.ofReal ((Real.sqrt (p * a y) - Real.sqrt (q * b y)) ^ 2) ∂ν
  have hmeasJ : Measurable fun y => ENNReal.ofReal ((Real.sqrt (p * a y) - Real.sqrt (q * b y)) ^ 2) := by
    fun_prop
  -- Step 1: (s - t)^2 ≤ J
  have step1 : ENNReal.ofReal ((s - t) ^ 2) ≤ J := by
    have hpt : ∀ y, ENNReal.ofReal (p * a y) + ENNReal.ofReal (q * b y) ≤
        ENNReal.ofReal ((Real.sqrt (p * a y) - Real.sqrt (q * b y)) ^ 2) +
          ENNReal.ofReal (s * t) * (ENNReal.ofReal (a y) + ENNReal.ofReal (b y)) := by
      intro y
      rw [← ENNReal.ofReal_add (mul_nonneg hp (ha0 y)) (mul_nonneg hq (hb0 y)),
        ← ENNReal.ofReal_add (ha0 y) (hb0 y), ← ENNReal.ofReal_mul (mul_nonneg hs0 ht0),
        ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (mul_nonneg hs0 ht0)
          (add_nonneg (ha0 y) (hb0 y)))]
      apply ENNReal.ofReal_le_ofReal
      rw [hpa, hqb]
      have hu := Real.sq_sqrt (ha0 y)
      have hv := Real.sq_sqrt (hb0 y)
      set u := Real.sqrt (a y)
      set v := Real.sqrt (b y)
      rw [← hu, ← hv, ← hss, ← htt]
      nlinarith [mul_nonneg (mul_nonneg hs0 ht0) (sq_nonneg (u - v))]
    have hint := lintegral_mono (μ := ν) hpt
    rw [lintegral_add_left (by fun_prop), lintegral_add_left hmeasJ, lintegral_const_mul _ (by fun_prop),
      lintegral_add_left (by fun_prop), hA, hB] at hint
    simp_rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hq] at hint
    rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), hA, hB] at hint
    simp only [mul_one] at hint
    have e : (s - t) ^ 2 = (p + q) - 2 * (s * t) := by nlinarith
    rw [e, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_add hp hq, tsub_le_iff_right]
    calc ENNReal.ofReal p + ENNReal.ofReal q ≤ J + ENNReal.ofReal (s * t) * (1 + 1) := hint
      _ = J + ENNReal.ofReal (2 * (s * t)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (ENNReal.ofReal (s * t)),
          one_add_one_eq_two]; simp
  -- Step 2
  have hpt2 : ∀ y, ENNReal.ofReal (p * (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) ≤
      2 * ENNReal.ofReal ((Real.sqrt (p * a y) - Real.sqrt (q * b y)) ^ 2) +
        2 * (ENNReal.ofReal ((s - t) ^ 2) * ENNReal.ofReal (b y)) := by
    intro y
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num)
        (mul_nonneg (sq_nonneg _) (hb0 y)))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpa, hqb]
    have hv := Real.sq_sqrt (hb0 y)
    set u := Real.sqrt (a y)
    set v := Real.sqrt (b y)
    rw [← hv, ← hss]
    nlinarith [sq_nonneg ((s * u - t * v) - (t - s) * v)]
  have hL : ENNReal.ofReal p * ∫⁻ y, ENNReal.ofReal ((Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) ∂ν =
      ∫⁻ y, ENNReal.ofReal (p * (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) ∂ν := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    congr 1; funext y; rw [ENNReal.ofReal_mul hp]
  rw [hL]
  calc _ ≤ ∫⁻ y, (2 * ENNReal.ofReal ((Real.sqrt (p * a y) - Real.sqrt (q * b y)) ^ 2) +
        2 * (ENNReal.ofReal ((s - t) ^ 2) * ENNReal.ofReal (b y))) ∂ν := lintegral_mono hpt2
    _ = 2 * J + 2 * ENNReal.ofReal ((s - t) ^ 2) := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hmeasJ,
        lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), hB, mul_one]
    _ ≤ 2 * J + 2 * J := by gcongr
    _ = 4 * J := by rw [← add_mul]; norm_num


/-- Density of a composition-product with respect to a dominating composition-product. -/
lemma compProd_eq_withDensity {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (ρX : Measure 𝒳) [IsFiniteMeasure ρX] (ξ : Kernel 𝒳 𝒴) [IsFiniteKernel ξ]
    (P : Measure 𝒳) [IsFiniteMeasure P] (hP : P ≪ ρX)
    (k : Kernel 𝒳 𝒴) [IsFiniteKernel k] (hk : ∀ x, k x ≪ ξ x) :
    P ⊗ₘ k = (ρX ⊗ₘ ξ).withDensity
      (fun z => P.rnDeriv ρX z.1 * Kernel.rnDeriv k ξ z.1 z.2) := by
  have hg : Measurable (fun z : 𝒳 × 𝒴 => P.rnDeriv ρX z.1 * Kernel.rnDeriv k ξ z.1 z.2) := by
    have := Kernel.measurable_rnDeriv k ξ
    have h2 : Measurable (fun z : 𝒳 × 𝒴 => P.rnDeriv ρX z.1) :=
      (Measure.measurable_rnDeriv P ρX).comp measurable_fst
    exact h2.mul this
  ext s hs
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_compProd (hg.indicator hs)]
  rw [← lintegral_rnDeriv_mul hP (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  congr 1; funext x
  have hkx : k x (Prod.mk x ⁻¹' s) = ∫⁻ y in Prod.mk x ⁻¹' s, Kernel.rnDeriv k ξ x y ∂ξ x := by
    rw [← Kernel.withDensity_apply' ξ (Kernel.measurable_rnDeriv k ξ),
      Kernel.withDensity_rnDeriv_eq (hk x)]
  rw [hkx, ← lintegral_const_mul _ (Kernel.measurable_rnDeriv_right k ξ x),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

/-- Conditional Hellinger distance as a kernel integral. -/
lemma hellingerSq_kernel_eq {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (κ η : Kernel 𝒳 𝒴) [IsFiniteKernel κ] [IsFiniteKernel η] (x : 𝒳) :
    FoundationsRL.DECLower.hellingerSq (κ x) (η x) =
      ∫⁻ y, ENNReal.ofReal ((Real.sqrt (Kernel.rnDeriv κ (κ + η) x y).toReal
        - Real.sqrt (Kernel.rnDeriv η (κ + η) x y).toReal) ^ 2) ∂((κ + η) x) := by
  unfold FoundationsRL.DECLower.hellingerSq
  rw [Kernel.coe_add, Pi.add_apply]
  apply lintegral_congr_ae
  have h1 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := κ + η) (a := x)
  have h2 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := η) (η := κ + η) (a := x)
  rw [Kernel.coe_add, Pi.add_apply] at h1 h2
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, hy2]

lemma lintegral_rnDeriv_kernel_toReal {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (k ξ : Kernel 𝒳 𝒴) [IsMarkovKernel k] [IsFiniteKernel ξ] (x : 𝒳) (hk : k x ≪ ξ x) :
    ∫⁻ y, ENNReal.ofReal (Kernel.rnDeriv k ξ x y).toReal ∂ξ x = 1 := by
  have h1 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := k) (η := ξ) (a := x)
  have e : ∫⁻ y, ENNReal.ofReal (Kernel.rnDeriv k ξ x y).toReal ∂ξ x =
      ∫⁻ y, Kernel.rnDeriv k ξ x y ∂ξ x := by
    apply lintegral_congr_ae
    filter_upwards [h1, Measure.rnDeriv_lt_top (k x) (ξ x)] with y hy1 hy2
    rw [ENNReal.ofReal_toReal (by rw [hy1]; exact hy2.ne)]
  rw [e, ← setLIntegral_univ, ← Kernel.withDensity_apply' ξ (Kernel.measurable_rnDeriv k ξ),
    Kernel.withDensity_rnDeriv_eq hk, measure_univ]

end L37Aux

open L37Aux in
theorem solution {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]
    (PX QX : Measure 𝒳) [IsProbabilityMeasure PX] [IsProbabilityMeasure QX]
    (κ η : Kernel 𝒳 𝒴) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ∫⁻ x, FoundationsRL.DECLower.hellingerSq (κ x) (η x) ∂PX ≤
      4 * FoundationsRL.DECLower.hellingerSq (PX ⊗ₘ κ) (QX ⊗ₘ η) := by
  set ρX : Measure 𝒳 := PX + QX with hρX
  set ξ : Kernel 𝒳 𝒴 := κ + η with hξ
  have hPX : PX ≪ ρX := Measure.AbsolutelyContinuous.rfl.add_right QX
  have hQX : QX ≪ ρX := Measure.AbsolutelyContinuous.rfl.add_right' PX
  have hκ : ∀ x, κ x ≪ ξ x := fun x => by
    rw [hξ, Kernel.coe_add, Pi.add_apply]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  have hη : ∀ x, η x ≪ ξ x := fun x => by
    rw [hξ, Kernel.coe_add, Pi.add_apply]; exact Measure.AbsolutelyContinuous.rfl.add_right' _
  set ρ : Measure (𝒳 × 𝒴) := ρX ⊗ₘ ξ with hρ
  set gP : 𝒳 × 𝒴 → ℝ≥0∞ := fun z => PX.rnDeriv ρX z.1 * Kernel.rnDeriv κ ξ z.1 z.2 with hgP
  set gQ : 𝒳 × 𝒴 → ℝ≥0∞ := fun z => QX.rnDeriv ρX z.1 * Kernel.rnDeriv η ξ z.1 z.2 with hgQ
  have hgPm : Measurable gP :=
    ((Measure.measurable_rnDeriv PX ρX).comp measurable_fst).mul (Kernel.measurable_rnDeriv κ ξ)
  have hgQm : Measurable gQ :=
    ((Measure.measurable_rnDeriv QX ρX).comp measurable_fst).mul (Kernel.measurable_rnDeriv η ξ)
  have eP : PX ⊗ₘ κ = ρ.withDensity gP := compProd_eq_withDensity ρX ξ PX hPX κ hκ
  have eQ : QX ⊗ₘ η = ρ.withDensity gQ := compProd_eq_withDensity ρX ξ QX hQX η hη
  have dP : (PX ⊗ₘ κ).rnDeriv ρ =ᵐ[ρ] gP := by rw [eP]; exact Measure.rnDeriv_withDensity _ hgPm
  have dQ : (QX ⊗ₘ η).rnDeriv ρ =ᵐ[ρ] gQ := by rw [eQ]; exact Measure.rnDeriv_withDensity _ hgQm
  have acP : PX ⊗ₘ κ ≪ ρ := by rw [eP]; exact withDensity_absolutelyContinuous _ _
  have acQ : QX ⊗ₘ η ≪ ρ := by rw [eQ]; exact withDensity_absolutelyContinuous _ _
  -- the real densities
  set p : 𝒳 → ℝ := fun x => (PX.rnDeriv ρX x).toReal with hp
  set q : 𝒳 → ℝ := fun x => (QX.rnDeriv ρX x).toReal with hq
  set a : 𝒳 → 𝒴 → ℝ := fun x y => (Kernel.rnDeriv κ ξ x y).toReal with ha
  set b : 𝒳 → 𝒴 → ℝ := fun x y => (Kernel.rnDeriv η ξ x y).toReal with hb
  have ham : Measurable (Function.uncurry a) := (Kernel.measurable_rnDeriv κ ξ).ennreal_toReal
  have hbm : Measurable (Function.uncurry b) := (Kernel.measurable_rnDeriv η ξ).ennreal_toReal
  have hpm : Measurable p := (Measure.measurable_rnDeriv PX ρX).ennreal_toReal
  have hqm : Measurable q := (Measure.measurable_rnDeriv QX ρX).ennreal_toReal
  set Jf : 𝒳 × 𝒴 → ℝ≥0∞ := fun z => ENNReal.ofReal
    ((Real.sqrt (p z.1 * a z.1 z.2) - Real.sqrt (q z.1 * b z.1 z.2)) ^ 2) with hJf
  have hJfm : Measurable Jf := by
    have h1 : Measurable (fun z : 𝒳 × 𝒴 => p z.1 * a z.1 z.2) := (hpm.comp measurable_fst).mul ham
    have h2 : Measurable (fun z : 𝒳 × 𝒴 => q z.1 * b z.1 z.2) := (hqm.comp measurable_fst).mul hbm
    exact ((h1.sqrt.sub h2.sqrt).pow_const 2).ennreal_ofReal
  have hjoint : FoundationsRL.DECLower.hellingerSq (PX ⊗ₘ κ) (QX ⊗ₘ η) =
      ∫⁻ x, ∫⁻ y, Jf (x, y) ∂ξ x ∂ρX := by
    rw [hellingerSq_eq_of_ac _ _ ρ acP acQ, ← Measure.lintegral_compProd hJfm]
    apply lintegral_congr_ae
    filter_upwards [dP, dQ] with z hz1 hz2
    rw [hz1, hz2, hJf, hgP, hgQ]
    simp only [ENNReal.toReal_mul, hp, hq, ha, hb]
  set Lf : 𝒳 → 𝒴 → ℝ≥0∞ := fun x y => ENNReal.ofReal
    ((Real.sqrt (a x y) - Real.sqrt (b x y)) ^ 2) with hLf
  have hLfm : Measurable (Function.uncurry Lf) := by
    have h1 : Measurable (fun z : 𝒳 × 𝒴 => a z.1 z.2) := ham
    have h2 : Measurable (fun z : 𝒳 × 𝒴 => b z.1 z.2) := hbm
    exact ((h1.sqrt.sub h2.sqrt).pow_const 2).ennreal_ofReal
  have hcond : ∀ x, FoundationsRL.DECLower.hellingerSq (κ x) (η x) = ∫⁻ y, Lf x y ∂ξ x :=
    fun x => hellingerSq_kernel_eq κ η x
  have hLm : Measurable (fun x => ∫⁻ y, Lf x y ∂ξ x) := hLfm.lintegral_kernel_prod_right
  simp_rw [hcond]
  rw [← lintegral_rnDeriv_mul hPX hLm.aemeasurable, hjoint,
    ← lintegral_const_mul _ (Measurable.lintegral_kernel_prod_right (f := fun x y => Jf (x, y))
      hJfm)]
  apply lintegral_mono_ae
  filter_upwards [Measure.rnDeriv_lt_top PX ρX] with x hx
  rw [← ENNReal.ofReal_toReal hx.ne]
  exact perx (ξ x) (a x) (b x) (ham.comp measurable_prodMk_left) (hbm.comp measurable_prodMk_left)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (lintegral_rnDeriv_kernel_toReal κ ξ x (hκ x)) (lintegral_rnDeriv_kernel_toReal η ξ x (hη x))
    (p x) (q x) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
