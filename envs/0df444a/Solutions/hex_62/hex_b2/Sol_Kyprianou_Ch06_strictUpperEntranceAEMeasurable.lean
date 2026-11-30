-- Prove2me | solution 1 for Kyprianou.Ch06.strictUpperEntranceAEMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:40:55.473463+00:00
-- url     : https://prove2.me/submissions/694159e8-bd18-426e-9b76-5d03a0f3fede

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (x : ℝ) :
    AEMeasurable (firstEntranceTime X 0 (Ioi x)) P := by
  let Q (q : ℚ) (w : Ω) : WithTop NNReal :=
    if 0 < (q : ℝ) ∧ x < X (Real.toNNReal (q : ℝ)) w
    then (Real.toNNReal (q : ℝ) : WithTop NNReal) else ⊤
  let T (w : Ω) := ⨅ q : ℚ, Q q w
  have hQ (q : ℚ) : Measurable (Q q) := by
    by_cases hq : 0 < (q : ℝ)
    · simp only [Q,hq,true_and]
      exact Measurable.ite (measurableSet_lt measurable_const (hX.1 _))
        measurable_const measurable_const
    · simp only [Q,hq,false_and,if_false]
      exact measurable_const
  have hT : Measurable T := Measurable.iInf hQ
  refine hT.aemeasurable.congr ?_
  filter_upwards [hX.2.2.2.2] with w hw
  apply le_antisymm
  · unfold firstEntranceTime
    apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    have htpos : 0 < t := ht.1
    have htx : x < X t w := by simpa using ht.2
    by_contra! hbad
    have hB : ∃ b : NNReal, t < b ∧ (b : WithTop NNReal) < T w := by
      by_cases hh : T w = ⊤
      · exact ⟨t+1, by simp, by rw [hh]; exact WithTop.coe_lt_top _⟩
      · lift T w to NNReal using hh with z hz
        have htz : t < z := WithTop.coe_lt_coe.mp hbad
        obtain ⟨b,htb,hbz⟩ := exists_between htz
        exact ⟨b,htb,WithTop.coe_lt_coe.mpr hbz⟩
    obtain ⟨b,htb,hbT⟩ := hB
    have he : ∀ᶠ u in nhdsWithin t (Ici t), x < X u w :=
      (hw t).1.tendsto (eventually_gt_nhds htx)
    obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    have htbr : (t : ℝ) < (b : ℝ) := by exact_mod_cast htb
    have hmid : (t : ℝ) < min ((t : ℝ) + ε) (b : ℝ) :=
      lt_min (by linarith) htbr
    obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn hmid
    have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hqt
    let u := Real.toNNReal (q : ℝ)
    have hu : (u : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqpos.le
    have hut : t ≤ u := by exact_mod_cast (show (t : ℝ) ≤ (u : ℝ) by rw [hu]; exact hqt.le)
    have hdist : dist u t < ε := by
      rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
      linarith [min_le_left ((t : ℝ)+ε) (b : ℝ)]
    have hux : x < X u w := hεsub ⟨hdist,hut⟩
    have hub : u < b := by
      exact_mod_cast (show (u : ℝ) < (b : ℝ) by rw [hu]; exact hqb.trans_le (min_le_right _ _))
    have hle : T w ≤ (u : WithTop NNReal) := by
      calc
        T w ≤ Q q w := iInf_le _ _
        _ = (u : WithTop NNReal) := by
          change (if 0 < (q : ℝ) ∧ x < X u w then (u : WithTop NNReal) else ⊤) = _
          rw [if_pos ⟨hqpos,hux⟩]
    exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hub).trans hbT)
  · apply le_iInf
    intro q
    by_cases hq : 0 < (q : ℝ) ∧ x < X (Real.toNNReal (q : ℝ)) w
    · simp only [Q,hq]
      apply sInf_le
      exact ⟨_,⟨by exact_mod_cast (show 0 < (Real.toNNReal (q : ℝ) : ℝ) by
        rw [Real.coe_toNNReal _ hq.1.le]; exact hq.1),by simpa using hq.2⟩,rfl⟩
    · simp only [Q,hq,if_false]
      exact le_top
