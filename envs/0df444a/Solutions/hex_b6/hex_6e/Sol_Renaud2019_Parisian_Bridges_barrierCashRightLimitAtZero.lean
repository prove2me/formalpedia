-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.barrierCashRightLimitAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:22:05.252845+00:00
-- url     : https://prove2.me/submissions/eb55b3cc-9f91-4fc4-9a89-d00ac9b3f61d

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_32.hex_61.Thm_Renaud2019_Parisian_Bridges_negativeOccupationHeightLimit
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The diagonal barrier cash is right-continuous at zero along a decreasing
sequence if its first value is finite. All diagonal strategies have the same
cash measure; only the sign of the reserve changes with the barrier. -/
theorem solution  {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (hp : 0 ≤ p)
    (b : ℕ → ℝ) (hbm : Antitone b) (hb : ∀ n, 0 ≤ b n)
    (hb0 : Tendsto b atTop (𝓝 0))
    (hPol : ∀ c ≥ 0, IsParisianPolicy L c (barrierStrategy L c c))
    (hfin : occupationPolicyValue L p q (b 0) (barrierStrategy L (b 0) (b 0)) ≠ ⊤) :
    Tendsto (fun n => occupationPolicyValue L p q (b n) (barrierStrategy L (b n) (b n))) atTop
      (𝓝 (occupationPolicyValue L p q 0 (barrierStrategy L 0 0))) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let D := barrierStrategy L 0 0
  let U := riskProcess L 0 D
  have hD (c : ℝ) : barrierStrategy L c c = D := by
    funext t ω
    simp [D,barrierStrategy,sub_self]
  have hU (c : ℝ) : riskProcess L c D = fun t ω => c+U t ω := by
    funext t ω
    dsimp [U,riskProcess]
    ring
  have hP (c : ℝ) (hc : 0 ≤ c) : IsParisianPolicy L c D := hD c ▸ hPol c hc
  obtain ⟨κ,hκ,hκD⟩ := dividendMeasure_global_sfinite_kernel_exists D (hP 0 le_rfl).1
  letI : IsSFiniteKernel κ := hκ
  let K := κ.restrict (measurableSet_Ici (a:=(0 : ℝ)))
  letI : IsSFiniteKernel K := inferInstanceAs (IsSFiniteKernel (κ.restrict (measurableSet_Ici (a:=(0 : ℝ)))))
  let μ := P ⊗ₘ K
  let f (c : ℝ) (z : Ω × ℝ) := ENNReal.ofReal (Real.exp (-q*z.2-p*(negativeOccupation
    (fun s ω => c+U s ω) z.2.toNNReal z.1).toReal))
  have hMeas (c : ℝ) (hc : 0 ≤ c) : Measurable (f c) := by
    have hO := (Bridges.occupationCashMeasurable L D c (hP c hc)).1
    rw [hU c] at hO
    have hm : Measurable (fun z : Ω × ℝ =>
        (negativeOccupation (fun s ω => c+U s ω) z.2.toNNReal z.1).toReal) :=
      (hO.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).ennreal_toReal
    exact (((measurable_const.mul measurable_snd).sub (measurable_const.mul hm)).exp).ennreal_ofReal
  have hEq (c : ℝ) (hc : 0 ≤ c) : (∫⁻ z, f c z ∂μ) =
      occupationPolicyValue L p q c (barrierStrategy L c c) := by
    rw [hD c,occupationPolicyValue,hU c]
    change (∫⁻ z, f c z ∂(P ⊗ₘ K)) = _
    rw [Measure.lintegral_compProd (hMeas c hc)]
    simp only [K,Kernel.restrict_apply,hκD,f]
  have hpt (z : Ω × ℝ) : Antitone (fun n => f (b n) z) ∧
      Tendsto (fun n => f (b n) z) atTop (𝓝 (f 0 z)) := by
    obtain ⟨hA,hLim⟩ := Bridges.negativeOccupationHeightLimit U z.1 z.2.toNNReal b hbm hb hb0
    refine ⟨?_,?_⟩
    · intro n m hnm
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hA' : (negativeOccupation (fun s ξ => b n+U s ξ) z.2.toNNReal z.1).toReal ≤
          (negativeOccupation (fun s ξ => b m+U s ξ) z.2.toNNReal z.1).toReal := neg_le_neg_iff.mp (hA hnm)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hA' hp) _
    · have hReal : Tendsto (fun n => -q*z.2 - p*(negativeOccupation
          (fun s ξ => b n+U s ξ) z.2.toNNReal z.1).toReal) atTop
          (𝓝 (-q*z.2 - p*(negativeOccupation U z.2.toNNReal z.1).toReal)) :=
        tendsto_const_nhds.sub (hLim.const_mul p)
      have hcont := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp hReal)
      simpa only [f, Function.comp_def,zero_add] using hcont
  have hInf (z : Ω × ℝ) : (⨅ n, f (b n) z) = f 0 z :=
    tendsto_nhds_unique (tendsto_atTop_iInf (hpt z).1) (hpt z).2
  have hanti : Antitone (fun n => f (b n)) := fun i j hij z => (hpt z).1 hij
  have hFin : (∫⁻ z, f (b 0) z ∂μ) ≠ ⊤ := by rwa [hEq _ (hb 0)]
  have hR := lintegral_iInf (μ:=μ) (fun n => hMeas (b n) (hb n)) hanti hFin
  simp_rw [hInf] at hR
  have hR' : occupationPolicyValue L p q 0 (barrierStrategy L 0 0) =
       ⨅ n, occupationPolicyValue L p q (b n) (barrierStrategy L (b n) (b n)) := by
    rw [←hEq 0 le_rfl,hR]
    congr 1
    funext n
    exact hEq _ (hb n)
  rw [hR']
  apply tendsto_atTop_iInf
  intro i j hij
  change occupationPolicyValue L p q (b j) (barrierStrategy L (b j) (b j)) ≤
    occupationPolicyValue L p q (b i) (barrierStrategy L (b i) (b i))
  rw [← hEq _ (hb j),←hEq _ (hb i)]
  exact lintegral_mono (hanti hij)
