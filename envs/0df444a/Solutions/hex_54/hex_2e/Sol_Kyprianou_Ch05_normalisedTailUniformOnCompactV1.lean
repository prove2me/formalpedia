-- Prove2me | solution 1 for Kyprianou.Ch05.normalisedTailUniformOnCompactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:31:09.88822+00:00
-- url     : https://prove2.me/submissions/05f09df5-95b3-471b-80ea-3c4d0baba7fd

import Theorems.hex_68.hex_ae.Thm_Kyprianou_Ch05_antitoneUniformOnPositiveCompactV1
import Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch05_positiveTailFiniteFromLevyIntegrabilityV1
import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Regularly varying Levy tails converge uniformly on positive compact intervals. -/
theorem solution (Pi : Measure Real) (k : Real → Real) (l : Filter Real) (alpha a b : Real)
    (ha : 0 < alpha) (hb : alpha < 1) (hA : 0 < a) (hab : a ≤ b)
    (hp : ∀ᶠ x in l, 0 < x ∧ 0 < k x)
    (hPi : (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤)
    (hlim : ∀ r : Real, 0 < r → Tendsto
      (fun x => (Pi (Ioi (r*x))).toReal/k x) l
      (nhds (r^(-alpha)/Real.Gamma (1-alpha)))) :
    ∀ e : Real, 0 < e → ∀ᶠ x in l, ∀ r ∈ Icc a b,
      |(Pi (Ioi (r*x))).toReal/k x-r^(-alpha)/Real.Gamma (1-alpha)| < e := by
  let F : Real → Real → Real := fun x r => (Pi (Ioi (r*x))).toReal/k x
  let g : Real → Real := fun r => r^(-alpha)/Real.Gamma (1-alpha)
  have hg : ContinuousOn g (Ioi 0) := by
    apply ContinuousOn.div_const
    exact continuous_id.continuousOn.rpow_const
      (fun r hr => Or.inl (show r ≠ 0 from ne_of_gt hr))
  have hm : ∀ᶠ x in l, AntitoneOn (F x) (Ioi 0) := by
    filter_upwards [hp] with x hx
    intro r hr s hs hrs
    apply div_le_div_of_nonneg_right _ hx.2.le
    exact ENNReal.toReal_mono
      (Kyprianou.Ch05.positiveTailFiniteFromLevyIntegrabilityV1 Pi hPi _
        (mul_pos hr hx.1)).ne
      (measure_mono (Ioi_subset_Ioi (mul_le_mul_of_nonneg_right hrs hx.1.le)))
  exact Kyprianou.Ch05.antitoneUniformOnPositiveCompactV1 l F g (Icc a b)
    isCompact_Icc (fun _ hr => hA.trans_le hr.1) hg hm hlim
