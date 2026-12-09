-- Prove2me | solution 1 for Noba2021.Bridges.drawdownDiscountAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:24:10.231517+00:00
-- url     : https://prove2.me/submissions/87ccfd9b-72e8-43ec-b06d-4fff36eee969

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q : ℝ) (hq : 0 < q) (hB : ¬ BV M) : Tendsto (nu M q) (𝓝[>]0) (𝓝 1) := by
  obtain ⟨D,hDm,hDc,_,hDa⟩ := Noba2021.Bridges.drawdownRegularVersion M
  let G (a : ℝ) (ω : Ω) := disc q (firstAbove D a ω)
  have he (a : ℝ) : nu M q a = ∫ ω, G a ω ∂P := by
    apply integral_congr_ae
    filter_upwards [hDa] with ω ho
    change disc q (firstBelow (upper M a a) 0 ω) = disc q (firstAbove D a ω)
    congr 1
    unfold firstBelow firstAbove
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq,upper,sub_self,← ho,sub_neg]
  have hC := Noba2021.Bridges.discountContinuous q hq
  have hm (a : ℝ) : Measurable (G a) := hC.measurable.comp
    (Noba2021.Bridges.strictPositivePassageMeasurable D a hDm hDc)
  have hDq := Noba2021.Bridges.discountedTwoExitOrder q hq.le
  have hb (a : ℝ) (ω : Ω) : ‖G a ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hDq.2.1 _).1]
    exact (hDq.2.1 _).2
  have hp : ∀ᵐ ω ∂P, Tendsto (fun a => G a ω) (𝓝[>]0) (𝓝 1) := by
    filter_upwards [hDa,Noba2021.Bridges.ubvStrictPassageZero M hB] with ω hd hpass
    have H : Tendsto (fun a : ℝ => (firstAbove D a ω : ℝ≥0∞)) (𝓝[>]0) (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun b hb => (not_lt_of_ge (show (0:ℝ≥0∞) ≤ b from bot_le) hb).elim,?_⟩
      intro b hb'
      have ht : firstBelow M.X 0 ω < b := hpass.2 ▸ hb'
      unfold firstBelow at ht
      obtain ⟨_,⟨t,ht0,hneg,rfl⟩,htb⟩ := sInf_lt_iff.mp ht
      have hD : 0 < D t ω := by
        rw [hd,Kyprianou.Ch03.reflectedSup]
        linarith [le_max_left 0 (LevyExtrema.SBA.runSup (fun s => M.X s ω) t)]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hD)] with a ha
      exact (sInf_le (show (t:WithTop ℝ≥0) ∈
        {u | ∃ s : ℝ≥0, 0 < s ∧ a < D s ω ∧ u = (s:WithTop ℝ≥0)} from ⟨t,ht0,ha,rfl⟩)).trans_lt htb
    have ht := (hC.continuousAt (x := (0:ℝ≥0∞))).tendsto.comp H
    have hzero : disc q (0:WithTop ℝ≥0) = 1 := by
      change disc q ((0:ℝ≥0):WithTop ℝ≥0) = 1
      simp only [disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe,NNReal.coe_zero,mul_zero,Real.exp_zero]
    change Tendsto (fun a : ℝ => disc q (firstAbove D a ω)) (𝓝[>]0)
      (𝓝 (disc q (0:WithTop ℝ≥0))) at ht
    rw [hzero] at ht
    exact ht
  rw [show nu M q = (fun a => ∫ ω, G a ω ∂P) from funext he]
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=𝓝[>] (0:ℝ)) (F:=G)
    (f:=fun _ => (1:ℝ)) (fun _ => 1)
    (Eventually.of_forall (fun i => (hm i).aestronglyMeasurable))
    (Eventually.of_forall (fun i => Eventually.of_forall (hb i))) (integrable_const _) hp
  simpa only [integral_const,probReal_univ,one_smul] using H
