-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_optimal_barrier_origin_under_threshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:54:29.817651+00:00
-- url     : https://prove2.me/submissions/43dc67cb-33bb-4b24-a1aa-9f84174abd7f

import Theorems.hex_32.hex_73.Thm_LoeffenRenaud2010_Bridges_actual_barrier_origin_dominance
import Theorems.hex_70.hex_61.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_origin_coefficient
import Theorems.hex_62.hex_40.Thm_LoeffenRenaud2010_Bridges_actual_log_convex_tail_absolutely_continuous
import Theorems.hex_97.hex_d6.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_integrable_and_unbounded_standing
import Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
import Theorems.hex_c1.hex_b8.Thm_AvramDividend_Classical_chat04_scale_zero_origin_of_unbounded_variation
import Theorems.hex_08.hex_93.Thm_AvramDividend_Classical_scale_derivZeroPlus_top_of_bv_infinite_negative_activity
import Mathlib.Tactic.Linarith
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν))
    (b : ℝ) (hb : 0 ≤ b)
    (hmax : ∀ t ≥ 0, LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K t ≤
      LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K b)
    (hgood : 0 < X.σ ∨ X.ν (Iio (0 : ℝ)) = ⊤ ∨
      (X.ν (Iio (0 : ℝ)) < ⊤ ∧
        K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q ≤ X.drift)) :
    S ≤ LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b 0 := by

  apply LoeffenRenaud2010.Bridges.actual_barrier_origin_dominance W q (LoeffenRenaud2010.meanRate X)
    S K b hb (hW.2.1 0 le_rfl) (hmax 0 le_rfl)
  by_cases hv : X.BoundedVariation
  · right
    by_cases hfin : X.ν (Iio (0 : ℝ)) < ⊤
    · have hth : K*(∫ y in Iio (0 : ℝ), -y ∂X.ν)+S*q ≤ X.drift := by
        rcases hgood with hσ | hinf | h
        · rw [hv.1] at hσ
          exact (lt_irrefl _ hσ).elim
        · exact (hfin.ne hinf).elim
        · exact h.2
      exact LoeffenRenaud2010.Bridges.actual_finite_activity_origin_coefficient
        X hX q S K hq.le W hW hm hv.1 hfin hlc hth
    · have hNeg (t : ℝ) (ht : t < 0) : X.ν (Iio t) < ⊤ := by
        let δ := min (-t) 1
        have hδ : 0 < δ := lt_min (neg_pos.mpr ht) zero_lt_one
        have hδ1 : δ ≤ 1 := min_le_right _ _
        have hs : Iio t ⊆ Iic (-δ) := by
          intro y hy
          have HH : δ ≤ -t := min_le_left _ _
          exact (mem_Iio.mp hy).le.trans (by linarith)
        exact (measure_mono hs).trans_lt
          (LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope X.ν δ hδ hδ1 X.ν_integrable hm).1
      have hAC := LoeffenRenaud2010.Bridges.actual_log_convex_tail_absolutely_continuous X.ν X.ν_Ici hNeg hlc
      have hmean := (LoeffenRenaud2010.Bridges.actual_finite_mean_integrable_and_unbounded_standing X hm).1
      have hS : X.Standing := ⟨hX,hmean,Or.inr (Or.inr hAC)⟩
      have hh := AvramDividend.Classical.scale_derivZeroPlus_top_of_bv_infinite_negative_activity X hS q hq W hW hv hfin
      simp [LoeffenRenaud2010.F,AvramDividend.Classical.scaleDeriv,AvramDividend.Classical.divE,hh]
  · left
    exact AvramDividend.Classical.chat04_scale_zero_origin_of_unbounded_variation X hv q hq W hW
