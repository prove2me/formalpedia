-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotentialPositiveHalflineNonzeroPositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:30:22.28318+00:00
-- url     : https://prove2.me/submissions/6b553e8a-7d0a-4b74-afed-9f1d2b15e8ea

import Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Strict increase gives a positive stopped value at each positive time. On the time interval [1,2] the surviving mass is bounded below by survival at two, so the positive-halfline potential is nonzero. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hd : 0 < d)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    (U 0).restrict (Ioi 0) ≠ 0 := by
  have hs := killedSubordinatorStrictMonoPositiveDriftV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hd
  have hpos (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      ENNReal.ofReal (Real.exp (-eta*2)) ≤
        P {w | (t.toNNReal : WithTop NNReal) < death w ∧ Y t.toNNReal w ∈ Ioi 0} := by
    have hsurv := hKilled.2.2.2.2.1 (2 : NNReal)
    norm_num at hsurv
    simp only [← neg_mul] at hsurv
    rw [← hsurv]
    apply measure_mono_ae
    filter_upwards [hs] with w hw h
    have htpos : 0 < t.toNNReal := Real.toNNReal_pos.mpr (by linarith [ht.1])
    have ht2 : t.toNNReal ≤ (2 : NNReal) := by
      change (t.toNNReal : ℝ) ≤ 2
      rw [Real.coe_toNNReal _ (by linarith [ht.1])]
      exact ht.2
    refine ⟨lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht2) h,?_⟩
    change 0 < Y t.toNNReal w
    rw [← congrFun hKilled.1.1.start_zero w]
    exact hw htpos
  have he := (hPotential 0 le_rfl).2 (Ioi (0 : ℝ)) measurableSet_Ioi
  simp only [neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul] at he
  let c := ENNReal.ofReal (Real.exp (-eta*2))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hb : c ≤ U 0 (Ioi 0) := by
    rw [he]
    calc
      c = ∫⁻ t in Ici (0 : ℝ), (Icc (1 : ℝ) 2).indicator (fun _ => c) t ∂volume := by
        rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          show Icc (1 : ℝ) 2 ∩ Ici 0 = Icc 1 2 from
            inter_eq_left.mpr (fun t ht => le_trans (by norm_num) ht.1),
          lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
        norm_num
      _ ≤ _ := by
        apply lintegral_mono
        intro t
        by_cases ht : t ∈ Icc (1 : ℝ) 2
        · rw [Set.indicator_of_mem ht]
          exact hpos t ht
        · rw [Set.indicator_of_notMem ht]
          exact bot_le
  exact fun h => (ne_of_gt (hc.trans_le hb)) (Measure.restrict_eq_zero.mp h)

