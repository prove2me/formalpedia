-- Prove2me | solution 1 for GlobalTheory.BadShare.convCalc_isProj_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:50:59.654339+00:00
-- url     : https://prove2.me/submissions/9b7b53d5-e8ff-4832-8a29-5b04e173d7e5

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_96.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GroupAlgebraOperatorConvolutionCalculus
import Theorems.hex_04.hex_f3.Thm_GlobalTheory_BadShare_convCalc_sub_left
import Theorems.hex_08.hex_3e.Thm_GlobalTheory_BadShare_convCalc_sub_right
import Theorems.hex_58.hex_56.Thm_GlobalTheory_BadShare_convCalc_dirac_left
import Theorems.hex_fa.hex_26.Thm_GlobalTheory_BadShare_convCalc_dirac_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.BadShare
theorem _root_.solution (a : G → ℂ) (ha : IsProj a) : IsProj (dirac - a) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [convCalc_sub_left, convCalc_sub_right, convCalc_sub_right, convCalc_dirac_left, convCalc_dirac_left,
      convCalc_dirac_right, ha.1]
    simp
  · simp only [Pi.sub_apply, map_sub, ha.2, dirac, inv_eq_one]
    split_ifs <;> simp
end GlobalTheory.BadShare
