-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.v_sep_of_gaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:33.672897+00:00
-- url     : https://prove2.me/submissions/30e95c5a-fc87-48d5-aebb-e65517cbe2bc

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap
import Theorems.hex_79.hex_f7.Thm_GlobalTheory_SignedHC_GridData_v_add_two_le_of_gaps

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
theorem _root_.solution (hv : ∀ i, 2 ≤ i → i < G.k → G.v (i + 1) + 2 ≤ G.v i) {i j : ℕ} (hi : 2 ≤ i) (hik : i ≤ G.k)
    (hj : 2 ≤ j) (hjk : j ≤ G.k) (h : G.v j < G.v i) : G.v j + 2 ≤ G.v i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact v_add_two_le_of_gaps hv d i hi hjk
  · omega
  · have := G.v_anti j i hj hij hik; omega
end GlobalTheory.SignedHC.GridData
