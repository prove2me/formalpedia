-- Prove2me | solution 1 for Kyprianou.Ch06.exponentialProductSurvivalWeightedReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:05:34.024914+00:00
-- url     : https://prove2.me/submissions/fee96d48-79cb-4d2f-b511-31b1d0273eee

import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Integrate a bounded reward on survival of an independent exponential horizon. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → WithTop NNReal) (W : Omega → ℝ)
    (hT : AEMeasurable T P) (hW : AEMeasurable W P)
    (hB : ∀ᵐ w ∂P, 0 ≤ W w ∧ W w ≤ 1)
    (p : ℝ) (hp : 0 < p) :
    (∫ z : Omega × ℝ, if T z.1 < (z.2.toNNReal:WithTop NNReal)
      then W z.1 else 0 ∂P.prod (expMeasure p)) =
      ∫ w, if T w = ⊤ then 0 else Real.exp (-p*(((T w).untopD (0:NNReal):NNReal):ℝ))*W w ∂P := by
  let Q := expMeasure p
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  let f (z : Omega × ℝ) := if T z.1 < (z.2.toNNReal:WithTop NNReal) then W z.1 else 0
  let g (z : Omega × ℝ) := if hT.mk T z.1 < (z.2.toNNReal:WithTop NNReal) then hW.mk W z.1 else 0
  have hg : Measurable g := by
    apply Measurable.ite
    · exact measurableSet_lt (hT.measurable_mk.comp measurable_fst)
        (Measurable.withTop_coe (continuous_real_toNNReal.measurable.comp measurable_snd))
    · exact hW.measurable_mk.comp measurable_fst
    · exact measurable_const
  have hfg : f =ᵐ[P.prod Q] g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hT.ae_eq_mk,
      Measure.quasiMeasurePreserving_fst.tendsto_ae hW.ae_eq_mk] with z hz hw
    dsimp [f,g]
    rw [hz,hw]
  have hf : Integrable f (P.prod Q) := by
    apply (integrable_const (1:ℝ)).mono' (hg.aemeasurable.congr hfg.symm).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hB] with z hz
    change ‖(if T z.1 < (z.2.toNNReal:WithTop NNReal) then W z.1 else 0)‖ ≤ 1
    by_cases h : T z.1 < (z.2.toNNReal:WithTop NNReal)
    · rw [if_pos h,Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2
    · rw [if_neg h]; norm_num
  change (∫ z, f z ∂P.prod Q) = _
  rw [integral_prod f hf]
  apply integral_congr_ae
  filter_upwards with w
  by_cases ht : T w = ⊤
  · rw [if_pos ht]
    have he : (fun y : ℝ => f (w,y)) = fun _ => (0:ℝ) := by
      funext y
      change (if T w < (y.toNNReal:WithTop NNReal) then W w else 0) = 0
      rw [ht,if_neg (not_lt_of_ge le_top)]
    rw [he,integral_zero]
  · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
    have he : (fun y : ℝ => f (w,y)) = (Ioi (u:ℝ)).indicator (fun _ => W w) := by
      funext y
      have hlt : T w < (y.toNNReal:WithTop NNReal) ↔ (u:ℝ) < y := by
        rw [← hu,WithTop.coe_lt_coe]
        by_cases hy : 0 ≤ y
        · exact (NNReal.coe_lt_coe.symm.trans (by rw [Real.coe_toNNReal _ hy]))
        · have hy' : y.toNNReal = 0 := Real.toNNReal_of_nonpos (le_of_not_ge hy)
          rw [hy']
          exact iff_of_false (not_lt_of_ge zero_le) (not_lt_of_ge (le_trans (le_of_not_ge hy) u.coe_nonneg))
      simp only [f,hlt,indicator,mem_Ioi]
    rw [he,integral_indicator measurableSet_Ioi,integral_const]
    rw [if_neg ht,← hu,WithTop.untopD_coe]
    rw [smul_eq_mul]
    change (Q.restrict (Ioi (u:ℝ)) univ).toReal * W w = _
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rw [AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real p (u:ℝ) hp u.coe_nonneg,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    ring
