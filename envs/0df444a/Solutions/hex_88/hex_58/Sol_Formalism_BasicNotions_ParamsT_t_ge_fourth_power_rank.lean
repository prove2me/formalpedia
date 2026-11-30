-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.t_ge_fourth_power_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:27:08.132545+00:00
-- url     : https://prove2.me/submissions/e9556d00-578f-42eb-9edc-5a70da9ff033

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Theorems.hex_62.hex_57.Thm_Formalism_BasicNotions_D7_eight_le_f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace ParamsT
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    128 * D.R.r ^ 4 ≤ D.R.t := by
  have hf := D.eight_le_f
  have h1 : D.R.f * D.R.r * (D.R.r + 1) ≤ T.nWn := T.nW_lo.1
  have h2 : 8 * D.R.r ^ 2 ≤ T.nWn := by
    refine le_trans ?_ h1
    calc 8 * D.R.r ^ 2 = 8 * D.R.r * D.R.r := by ring
      _ ≤ D.R.f * D.R.r * (D.R.r + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hf) (Nat.le_succ _)
  have h3 : 2 * T.nWn ≤ T.TO := by
    have := T.TO_nW
    have h' : 2 * T.nWn ≤ (T.Dp + 2) * T.nWn := Nat.mul_le_mul_right _ (by omega)
    omega
  have h4 : 128 * D.R.r ^ 4 ≤ T.TO * T.nWn := by
    calc 128 * D.R.r ^ 4 = (2 * (8 * D.R.r ^ 2)) * (8 * D.R.r ^ 2) := by ring
      _ ≤ (2 * T.nWn) * T.nWn := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h2
      _ ≤ T.TO * T.nWn := Nat.mul_le_mul_right _ h3
  have h5 : D.R.r ≤ T.nP := by
    rw [T.nP_eq]
    have : D.R.r ≤ 8 * D.R.f * D.R.r := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h6 := T.split
  omega
end ParamsT
end Formalism.BasicNotions
