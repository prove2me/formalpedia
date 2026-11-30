-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.lintegral_stochasticIntegralBrownian_pow_four_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:08:50.650619+00:00
-- url     : https://prove2.me/submissions/2cbfa7ee-d43c-4f3f-9be6-53dbf5285428

import Definitions.hex_f3.hex_d6.Def_LevyStochCalc_Brownian_ItoFourthMomentLintegral_F001
import Definitions.hex_f0.hex_bf.Def_LevyStochCalc_Brownian_ItoL2CompletionMaster_F002
import Theorems.hex_93.hex_1e.Thm_LevyStochCalc_Brownian_Ito_abs_clamp_sub_le
namespace LevyStochCalc.Brownian.Ito
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
universe u
variable {Ω : Type u} [MeasurableSpace Ω]
section LintegralForm
variable {P : Measure Ω} [IsProbabilityMeasure P] (W : LevyStochCalc.Brownian.BrownianMotion P)
  (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsBrownianFiltration W ℱ)
include hℱ in
theorem _root_.solution
    (H : Ω → ℝ → ℝ) (hm : Measurable (Function.uncurry H))
    (hp : Probability.ProgressivelyMeasurable ℱ H)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {C : ℝ} (hC0 : 0 ≤ C) (hCH : ∀ ω s, |H ω s| ≤ C)
    {T : ℝ} (hT : 0 < T) :
    ∫⁻ ω, (‖stochasticIntegralBrownian W ℱ hℱ H hm hp hq T ω‖₊ : ℝ≥0∞) ^ 4 ∂P
      ≤ ENNReal.ofReal ((6 + gaussianFourthMoment) * C ^ 4 * T ^ 2) := by
  classical
  choose G0 hG0adapt hG0within using fun n : ℕ =>
    exists_adaptedSimple_within ℱ H hm hp hT (hq T hT)
      (show (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ from ENNReal.inv_pos.mpr
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩))
  have hGadapt : ∀ n, ∀ i : Fin ((G0 n).truncate C).N,
      @MeasureTheory.StronglyMeasurable Ω ℝ _
        (ℱ (((G0 n).truncate C).partition i.castSucc)) (((G0 n).truncate C).ξ i) :=
    fun n => SimplePredictable.truncate_adapt ℱ (G0 n) C (hG0adapt n)
  have hGbdd : ∀ n, ∀ (i : Fin ((G0 n).truncate C).N) (ω : Ω),
      |((G0 n).truncate C).ξ i ω| ≤ C := fun n i ω => (G0 n).abs_truncate_xi_le hC0 i ω
  have hGwithin : ∀ n, ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖((G0 n).truncate C).eval s ω - H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P
      ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    refine le_trans ?_ (hG0within n).le
    refine lintegral_mono fun ω => lintegral_mono fun s => ?_
    have hle : ‖((G0 n).truncate C).eval s ω - H ω s‖₊ ≤ ‖H ω s - (G0 n).eval s ω‖₊ := by
      rw [← NNReal.coe_le_coe]
      simp only [coe_nnnorm, Real.norm_eq_abs]
      rw [(G0 n).truncate_eval hC0 s ω, abs_sub_comm (H ω s)]
      exact abs_clamp_sub_le hC0 (hCH ω s)
    exact pow_le_pow_left' (ENNReal.coe_le_coe.mpr hle) 2
  have htol : Filter.Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun n : ℕ => n + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => Nat.le_succ n) Filter.tendsto_id
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp hg
    refine h.congr fun n => ?_
    simp [Nat.cast_add_one]
  have hsq : Filter.Tendsto (fun n => ∫⁻ ω,
      (‖simpleIntegral W ((G0 n).truncate C) T ω
        - stochasticIntegralBrownian W ℱ hℱ H hm hp hq T ω‖₊ : ℝ≥0∞) ^ 2 ∂P)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htol
      (Filter.Eventually.of_forall fun _ => bot_le) (Filter.Eventually.of_forall fun n => ?_)
    rw [isometry_simple_sub_stochasticIntegralBrownian W ℱ hℱ ((G0 n).truncate C)
      (hGadapt n) H hm hp hq hT]
    exact hGwithin n
  have heL : Filter.Tendsto (fun n => MeasureTheory.eLpNorm
      (fun ω => simpleIntegral W ((G0 n).truncate C) T ω
        - stochasticIntegralBrownian W ℱ hℱ H hm hp hq T ω) 2 P) Filter.atTop (nhds 0) := by
    have hrw : ∀ n, MeasureTheory.eLpNorm
        (fun ω => simpleIntegral W ((G0 n).truncate C) T ω
          - stochasticIntegralBrownian W ℱ hℱ H hm hp hq T ω) 2 P
        = (∫⁻ ω, (‖simpleIntegral W ((G0 n).truncate C) T ω
            - stochasticIntegralBrownian W ℱ hℱ H hm hp hq T ω‖₊ : ℝ≥0∞) ^ 2 ∂P)
              ^ ((2 : ℝ))⁻¹ := by
      intro n
      rw [← eLpNorm_two_rpow_eq_lintegral_sq]
      exact (ENNReal.rpow_rpow_inv (by norm_num) _).symm
    simp_rw [hrw]
    have h := (ENNReal.continuous_rpow_const (y := ((2 : ℝ))⁻¹)).tendsto 0 |>.comp hsq
    simpa [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < ((2 : ℝ))⁻¹)] using h
  have hmeasG : ∀ n, Measurable (simpleIntegral W ((G0 n).truncate C) T) := by
    intro n
    unfold simpleIntegral
    exact Finset.measurable_sum _ fun i _ =>
      (((G0 n).truncate C).ξ_measurable i).mul
        ((W.measurable_eval _).sub (W.measurable_eval _))
  have hmeasSI : Measurable (stochasticIntegralBrownian W ℱ hℱ H hm hp hq T) :=
    ((stochasticIntegralBrownian_stronglyAdapted W ℱ hℱ H hm hp hq T).mono (ℱ.le T)).measurable
  have hTIM : MeasureTheory.TendstoInMeasure P
      (fun n => simpleIntegral W ((G0 n).truncate C) T) Filter.atTop
      (stochasticIntegralBrownian W ℱ hℱ H hm hp hq T) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => (hmeasG n).aestronglyMeasurable) hmeasSI.aestronglyMeasurable heL
  obtain ⟨ns, -, hns_ae⟩ := hTIM.exists_seq_tendsto_ae
  have hcont : Continuous fun x : ℝ => (‖x‖₊ : ℝ≥0∞) ^ 4 := by
    have hfun : (fun x : ℝ => (‖x‖₊ : ℝ≥0∞) ^ 4)
        = fun x : ℝ => ((‖x‖₊ ^ 4 : ℝ≥0) : ℝ≥0∞) := by
      funext x; rw [ENNReal.coe_pow]
    rw [hfun]
    exact ENNReal.continuous_coe.comp (continuous_nnnorm.pow 4)
  have hfatou : ∫⁻ ω,
      (‖stochasticIntegralBrownian W ℱ hℱ H hm hp hq T ω‖₊ : ℝ≥0∞) ^ 4 ∂P
      ≤ Filter.liminf (fun k => ∫⁻ ω,
        (‖simpleIntegral W ((G0 (ns k)).truncate C) T ω‖₊ : ℝ≥0∞) ^ 4 ∂P) Filter.atTop := by
    have h1 : ∀ᵐ ω ∂P,
        (‖stochasticIntegralBrownian W ℱ hℱ H hm hp hq T ω‖₊ : ℝ≥0∞) ^ 4
        = Filter.liminf (fun k =>
            (‖simpleIntegral W ((G0 (ns k)).truncate C) T ω‖₊ : ℝ≥0∞) ^ 4) Filter.atTop := by
      filter_upwards [hns_ae] with ω hω
      exact ((hcont.tendsto _).comp hω).liminf_eq.symm
    rw [lintegral_congr_ae h1]
    exact lintegral_liminf_le fun k => (hcont.measurable.comp (hmeasG (ns k)))
  refine hfatou.trans (Filter.liminf_le_of_frequently_le
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun k => ?_)))
  exact SimplePredictable.lintegral_simpleIntegral_pow_four_le W ℱ hℱ
    ((G0 (ns k)).truncate C) (hGadapt (ns k)) hC0 (hGbdd (ns k))
end LintegralForm
end LevyStochCalc.Brownian.Ito
