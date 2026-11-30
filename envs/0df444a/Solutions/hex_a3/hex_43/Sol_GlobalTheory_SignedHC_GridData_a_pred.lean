-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.a_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:38:03.830057+00:00
-- url     : https://prove2.me/submissions/030904b7-c791-4738-9fe6-88cc9904b441

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_e1.hex_eb.Thm_GlobalTheory_SignedHC_GridData_a_eq_succ_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution {i : ℕ} (hi : 1 ≤ i) : G.a (i - 1) = G.a i + G.ga := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact G.a_eq_succ_add i
end GlobalTheory.SignedHC.GridData
