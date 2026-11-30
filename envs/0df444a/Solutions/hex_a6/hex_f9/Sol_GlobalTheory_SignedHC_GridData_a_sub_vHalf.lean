-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.a_sub_vHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:43:57.826627+00:00
-- url     : https://prove2.me/submissions/3e6f2a6f-01a8-4e0c-a94a-939e0229df80

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap
import Theorems.hex_7d.hex_db.Thm_GlobalTheory_SignedHC_GridData_v_le_v_two
import Theorems.hex_8d.hex_c3.Thm_GlobalTheory_SignedHC_GridData_a_real
import Theorems.hex_b4.hex_70.Thm_GlobalTheory_SignedHC_GridData_vHalf_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData
variable {G : GridData}
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution {i j : ℕ} (hi : i ≤ G.m) (hj : 2 ≤ j) (hjk : j ≤ G.k) :
    (G.ga : ℝ) + 1 ≤ ((G.a i : ℚ) : ℝ) - ((G.vHalf j : ℚ) : ℝ) := by
  rw [a_real, vHalf_real]
  have h1 : (G.v j : ℝ) ≤ G.v 2 := by exact_mod_cast (v_le_v_two hj hjk).2
  have h2 : (i : ℝ) ≤ G.m := by exact_mod_cast hi
  have h3 : (0 : ℝ) ≤ G.ga := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h2) h3]
end GlobalTheory.SignedHC.GridData
