-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.canonical_rational_clock_supremum_observer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:20:29.019309+00:00
-- url     : https://prove2.me/submissions/4d7d8574-d878-4312-b18b-e1cdd47bdd9a

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution :
    ∃ G : ℝ × ((ℝ≥0 → ℝ) × ℝ≥0∞) → ℝ≥0∞, Measurable G ∧
      ∀ (x : ℝ) (f : ℝ≥0 → ℝ) (e : ℝ≥0∞),
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      G (x,f,e) =
        sSup ((fun t : ℝ≥0 => (Real.toNNReal (f t-x) : ℝ≥0∞)) '' {t | (t : ℝ≥0∞) < e}) := by
  classical
  let rationalClockSupremum (x : ℝ) (p : (ℝ≥0 → ℝ) × ℝ≥0∞) : ℝ≥0∞ :=
    ⨆ q : ℚ, if (Real.toNNReal (q : ℝ) : ℝ≥0∞) < p.2
      then (Real.toNNReal (p.1 (Real.toNNReal (q : ℝ)) - x) : ℝ≥0∞) else 0
  have measurableRationalClockSupremumJoint :
      Measurable (fun p : ℝ × ((ℝ≥0 → ℝ) × ℝ≥0∞) => rationalClockSupremum p.1 p.2) := by
    unfold rationalClockSupremum
    apply Measurable.iSup
    intro q
    have hEval : Measurable (fun p : ℝ × ((ℝ≥0 → ℝ) × ℝ≥0∞) =>
        p.2.1 (Real.toNNReal (q : ℝ))) :=
      (measurable_pi_apply (Real.toNNReal (q : ℝ))).comp (measurable_fst.comp measurable_snd)
    exact (ENNReal.continuous_coe.measurable.comp
      (continuous_real_toNNReal.measurable.comp (hEval.sub measurable_fst))).ite
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)) measurable_const
  have rationalClockSupremumEqOfRightContinuous (x : ℝ) (f : ℝ≥0 → ℝ) (e : ℝ≥0∞)
      (hf : ∀ t, ContinuousWithinAt f (Ici t) t) :
      rationalClockSupremum x (f,e) =
        sSup ((fun t : ℝ≥0 => (Real.toNNReal (f t-x) : ℝ≥0∞)) '' {t | (t : ℝ≥0∞) < e}) := by
    let R := rationalClockSupremum x (f,e)
    let g : ℝ≥0 → ℝ≥0∞ := fun t => Real.toNNReal (f t-x)
    change R = sSup (g '' {t | (t : ℝ≥0∞) < e})
    apply le_antisymm
    · apply iSup_le
      intro q
      change (if (Real.toNNReal (q : ℝ) : ℝ≥0∞) < e then g (Real.toNNReal (q : ℝ)) else 0) ≤ _
      split_ifs with h
      · exact le_sSup ⟨_,h,rfl⟩
      · exact zero_le
    · apply sSup_le
      rintro y ⟨t,ht,rfl⟩
      by_contra! h
      have hg : Tendsto g (nhdsWithin t (Ici t)) (nhds (g t)) :=
        ENNReal.continuous_coe.continuousAt.tendsto.comp
          (continuous_real_toNNReal.continuousAt.tendsto.comp ((hf t).sub_const x))
      have hG := hg.eventually (lt_mem_nhds h)
      have ht' : (t : ℝ≥0∞) < e := ht
      have hE : ∀ᶠ u : ℝ≥0 in nhdsWithin t (Ici t), (u : ℝ≥0∞) < e :=
        nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ht'))
      obtain ⟨d,hd,hball⟩ := Metric.mem_nhdsWithin_iff.mp (hG.and hE)
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ)+d by linarith)
      let r := Real.toNNReal (q : ℝ)
      have hR : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
      have htr : t ≤ r := by rw [← NNReal.coe_le_coe,hR]; exact hq.le
      have hdist : r ∈ Metric.ball t d := by
        rw [Metric.mem_ball,NNReal.dist_eq,hR,abs_of_nonneg (sub_nonneg.mpr hq.le)]
        linarith
      obtain ⟨hRg,hRe⟩ := hball ⟨hdist,htr⟩
      have hle : g r ≤ R := by
        refine le_trans ?_ (le_iSup _ q)
        exact le_of_eq (if_pos hRe).symm
      exact hRg.not_ge hle
  exact ⟨_,measurableRationalClockSupremumJoint,rationalClockSupremumEqOfRightContinuous⟩
