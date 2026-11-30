-- Prove2me | solution 1 for Formalism.MainNotions.GapDS.thrDS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:36.461278+00:00
-- url     : https://prove2.me/submissions/4a5ee9c3-3dee-4859-91bf-48ebd12b647b

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_2a.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
import Theorems.hex_85.hex_67.Thm_Formalism_MainNotions_GapDS_pOf_le
import Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_GapDS_qOf_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GapDS
open Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.GapDS
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) : thrDS ε ≤ (n : ℝ) ^ 3 + 1 := by
  unfold thrDS
  have hp : (pOf ε : ℝ) ≤ n := by exact_mod_cast pOf_le ε
  have hq : (qOf ε : ℝ) ≤ n := by exact_mod_cast qOf_le ε
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ pOf ε := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ qOf ε := Nat.cast_nonneg _
  have : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) ≤ (n : ℝ) * n * n :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp h0) hq h2 (mul_nonneg h0 h0)
  nlinarith
end Formalism.MainNotions.GapDS
