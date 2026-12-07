-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.reflected_clock_survival_is_maximum_below
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:23:14.204105+00:00
-- url     : https://prove2.me/submissions/321aba15-eafb-4d61-b99c-a2efb3afdca3

import Theorems.hex_87.hex_ba.Thm_Kyprianou_Ch10_Exercise102Repair_positive_exponential_tail_determines_law
import Theorems.hex_ac.hex_98.Thm_Kyprianou_Ch10_Exercise102Repair_exponential_product_clock_avoids_passage
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_b6.hex_26.Thm_AvramDividend_Classical_avram_ws01e_b_runningSup_gt_iff_strict_upcrossing_before_horizon
import Theorems.hex_43.hex_90.Thm_AvramDividend_Classical_levy_exponential_real_clock_extrema_drawdown_measurable
import Theorems.hex_42.hex_c2.Thm_AvramDividend_Classical_levy_positive_root_true_exp_clock_supremum_tail_ws01d
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : Time) (hx : 0 < x)
    {F : Filtration Time m} (R : AvramDividend.Classical.SpectrallyNegativeLevy (X.law (x : ℝ)) F)
    (hR : ∀ t w, R.X t w = X.path 0 w-X.path t w)
    (q lam : ℝ) (hq : 0 < q) (hlam : 0 < lam) (hroot : R.ψ lam = q) :
    let M : Ω × ℝ → ℝ := fun p => AvramDividend.Classical.runningSup R p.2.toNNReal p.1
    let Pq := (X.law (x : ℝ)).prod (expMeasure q)
    Pq.map M = expMeasure lam ∧
      (∀ᵐ p ∂Pq, (p.2.toNNReal : Mass) < Levy.firstStrictNegative X.path p.1 ↔ M p < (x : ℝ)) := by
  let P := X.law (x : ℝ)
  let Pq := P.prod (expMeasure q)
  letI : IsProbabilityMeasure P := X.probability _
  letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let M : Ω × ℝ → ℝ := fun p => AvramDividend.Classical.runningSup R p.2.toNNReal p.1
  have hM : Measurable M :=
    (AvramDividend.Classical.levy_exponential_real_clock_extrema_drawdown_measurable R).fst.fst
  letI : IsProbabilityMeasure (Pq.map M) := Measure.isProbabilityMeasure_map hM.aemeasurable
  have hLaw : Pq.map M = expMeasure lam := by
    refine Kyprianou.Ch10.Exercise102Repair.positive_exponential_tail_determines_law (Pq.map M) lam hlam fun b hb => ?_
    rw [Measure.map_apply hM measurableSet_Ioi]
    exact AvramDividend.Classical.levy_positive_root_true_exp_clock_supremum_tail_ws01d R q hq lam hlam hroot b hb
  refine ⟨hLaw,?_⟩
  have hNoM : ∀ᵐ p ∂Pq, M p ≠ (x : ℝ) := by
    rw [ae_iff]
    have hS : M ⁻¹' ({(x : ℝ)} : Set ℝ) = {p | ¬ M p ≠ (x : ℝ)} := by ext; simp
    rw [← hS,← Measure.map_apply hM (measurableSet_singleton _),hLaw]
    exact (withDensity_absolutelyContinuous _ _) (measure_singleton (x : ℝ))
  have hNoT := Kyprianou.Ch10.Exercise102Repair.exponential_product_clock_avoids_passage P q hq (Levy.firstStrictNegative X.path)
    (Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX)
  have h0 : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable _ (measurableSet_singleton _))).mpr (X.initial _)
  have hInit : ∀ᵐ p ∂Pq, X.path 0 p.1 = (x : ℝ) := Measure.quasiMeasurePreserving_fst.ae h0
  filter_upwards [hNoM,hNoT,hInit] with p hm ht hw
  have hClock :
      (⨅ (s : Time) (_ : (x : ℝ) < R.X s p.1), (s : Mass)) =
        Levy.firstStrictNegative X.path p.1 := by
    apply le_antisymm
    · apply le_sInf
      intro v hv
      have hh : v ≠ ⊤ ∧ X.path v.toNNReal p.1 < 0 := hv
      have hR' : (x : ℝ) < R.X v.toNNReal p.1 := by rw [hR,hw]; linarith [hh.2]
      exact (iInf_le_of_le v.toNNReal (iInf_le _ hR')).trans (le_of_eq (ENNReal.coe_toNNReal hh.1))
    · apply le_iInf
      intro s
      apply le_iInf
      intro hs
      have hR' : X.path s p.1 < 0 := by rw [hR,hw] at hs; linarith
      exact sInf_le ⟨ENNReal.coe_ne_top,by simpa using hR'⟩
  have hI := AvramDividend.Classical.avram_ws01e_b_runningSup_gt_iff_strict_upcrossing_before_horizon
    R (x : ℝ) x.coe_nonneg p.1 p.2.toNNReal
  rw [hClock] at hI
  change _ ↔ M p < (x : ℝ)
  constructor
  · intro h
    exact (le_of_not_gt (fun hm' => (hI.mp hm').not_ge h.le)).lt_of_ne hm
  · intro h
    exact (le_of_not_gt (fun ht' => (hI.mpr ht').not_ge h.le)).lt_of_ne ht
