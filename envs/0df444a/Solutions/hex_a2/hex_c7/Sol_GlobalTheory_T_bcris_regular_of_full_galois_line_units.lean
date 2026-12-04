-- Prove2me | solution 1 for GlobalTheory.T.bcris_regular_of_full_galois_line_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:03:12.757504+00:00
-- url     : https://prove2.me/submissions/57c4ff21-970a-460b-85da-027474368f87

import Mathlib
import Definitions.hex_4f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfFullGaloisLineUnits
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_6b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfFullGaloisLineUnitsStatement
import Theorems.hex_2f.hex_27.Thm_GlobalTheory_MemLoc_regular_of_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (C : Core l), (∀ b : Per.Bcris l, b ≠ 0 → (∀ g : GQ l, ∃ x : ℚ_[l], Per.σB g b = C.qB x * b) → IsUnit b) → C.Regular := by
  first | exact @GlobalTheory.MemLoc.regular_of_full | exact GlobalTheory.MemLoc.regular_of_full | (intros; apply GlobalTheory.MemLoc.regular_of_full <;> assumption)
end _root_.GlobalTheory.T
