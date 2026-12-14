-- Prove2me | solution 1 for BorelRobustMDP.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:15.679992+00:00
-- url     : https://prove2.me/submissions/b439d015-a443-4401-99ba-99aebc2770fe

import Mathlib
import Definitions.hex_be.hex_25.Def_MDPFinance_Bellman_History
import Definitions.hex_00.hex_ac.Def_BorelRobustMDP_RobustModel

open MeasureTheory ProbabilityTheory BorelRobustMDP
open MDPFinance.Bellman (Hist)

universe u v

theorem solution {E A : Type u} {Z : Type v} [MeasurableSpace E] [MeasurableSpace A]
    [MeasurableSpace Z] {N : ℕ} (R : RobustModel E A Z N) (n : ℕ) (hn : n < N)
    (g : Hist E A n × A → R.Amb (n + 1)) (hg : Measurable g) :
    ∃ κ : Kernel (Hist E A n × A) Z, IsMarkovKernel κ ∧ ∀ y, κ y = (g y).measure := by
  have hpos : 1 ≤ n + 1 := Nat.succ_pos n
  have : IsProbabilityMeasure (R.P (n + 1)) := R.isProbabilityMeasure_P _ hpos hn
  have hQ (Q : R.Amb (n + 1)) : Q.measure ∈ Mq (R.P (n + 1)) R.q :=
    R.subset_Mq _ hpos hn Q.2
  have hm : Measurable (fun Q : R.Amb (n + 1) => Q.measure) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hi : MemLp (s.indicator (1 : Z → ℝ)) R.p (R.P (n + 1)) :=
      (memLp_const (1 : ℝ)).indicator hs
    let f := hi.toLp _
    have hc : Continuous (fun Q : R.Amb (n + 1) => ∫ z, f z ∂Q.measure) :=
      continuous_iInf_dom (i := f) continuous_induced_dom
    have heq : (fun Q : R.Amb (n + 1) => ENNReal.ofReal (∫ z, f z ∂Q.measure)) =
        (fun Q => Q.measure s) := by
      funext Q
      have : IsProbabilityMeasure Q.measure := (hQ Q).1
      rw [integral_congr_ae ((hQ Q).2.1.ae_eq hi.coeFn_toLp), integral_indicator_one hs,
        ofReal_measureReal]
    rw [← heq]
    exact hc.measurable.ennreal_ofReal
  exact ⟨⟨fun y => (g y).measure, hm.comp hg⟩, ⟨fun y => (hQ (g y)).1⟩, fun _ => rfl⟩
