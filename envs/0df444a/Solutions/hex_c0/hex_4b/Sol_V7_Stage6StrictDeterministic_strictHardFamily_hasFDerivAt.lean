-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictHardFamily_hasFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:39.681118+00:00
-- url     : https://prove2.me/submissions/e459c28e-bf55-45b5-b195-a328de4662b0

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Theorems.hex_66.hex_95.Thm_V7_Stage6StrictDeterministic_hardValue_hasDerivAt


set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (x0 : StrictPoint)
    (hH : 0 < H) (x : StrictPoint) :
    HasFDerivAt (strictHardFamily eps x0 H)
      (scalarPairingCLM (hardSlope eps H (x 0 - x0 0))) x := by
  have hz : HasFDerivAt (fun y : StrictPoint ↦ y 0 - x0 0)
      (ContinuousLinearMap.proj 0 : StrictPoint →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj 0 : StrictPoint →L[ℝ] ℝ).hasFDerivAt.sub_const
      (x0 0)
  have hs := (hardValue_hasDerivAt (eps := eps) hH (x 0 - x0 0)).hasFDerivAt
  have hc := hs.comp x hz
  change HasFDerivAt (strictHardFamily eps x0 H)
    ((ContinuousLinearMap.toSpanSingleton ℝ
      (hardSlope eps H (x 0 - x0 0))).comp
        (ContinuousLinearMap.proj 0 : StrictPoint →L[ℝ] ℝ)) x
  apply hc.congr_of_eventuallyEq
  filter_upwards [] with y
  rfl
end V7.Stage6StrictDeterministic
