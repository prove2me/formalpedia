-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.second_branch_of_rationality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:48:30.015659+00:00
-- url     : https://prove2.me/submissions/81e57b0a-998b-4a51-904b-9a1998a3772a

import Definitions.hex_51.hex_6f.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_MixedChange
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_a3.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfRationality
import Theorems.hex_44.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_LemB_ontoAll_of
import Theorems.hex_8e.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_LemB_duCount_holds
import Theorems.hex_20.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_LemB_second_branch_of_surjectivity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (hRC : ∀ (D : D7) (u : D.what₂.Word), RatInC D u) (hRG : ∀ (D : D7) (u : D.what₂.Word), RatGL D u) :
    ∀ (D : D7) (u : D.what₂.Word), Formalism.MainNotions.RT.SecondBranchIntegralityUnderForms D u :=
  second_branch_of_surjectivity (fun D u => ontoAll_of (hRC D u) (hRG D u)) duCount_holds
end Formalism.L2.GlobalTheoryTheory.LemB
