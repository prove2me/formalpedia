-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.second_branch_of_coordinates_and_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:46:52.244735+00:00
-- url     : https://prove2.me/submissions/b7442914-baf6-4971-bf2e-e4d72f0746e3

import Definitions.hex_31.hex_be.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_CrdLBwLe
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_29.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfCoordinatesAndCount
import Theorems.hex_c6.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_LemB_lenLen2_of_coordOnto
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_a1.hex_d3.Thm_Formalism_L2_G_Triv_admS
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0
import Theorems.hex_98.hex_8b.Thm_Formalism_MainNotions_lemmaB_second_branch_of_length_formula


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (hC : ∀ (D : D7) (u : D.what₂.Word), SecondBranchCoordinates D u)
    (hd : ∀ (D : D7) (u : D.what₂.Word), Forms0 D u → admS D u → DuCount D u) :
    ∀ (D : D7) (u : D.what₂.Word), Formalism.MainNotions.RT.SecondBranchIntegralityUnderForms D u := fun D u =>
  Formalism.MainNotions.lemmaB_second_branch_of_length_formula D u fun _ hT => by
    obtain ⟨⟨Ch, chOf, T, -⟩, hA⟩ := hT
    exact lenLen2_of_coordOnto T.to0 hA (hC D u) (hd D u T.to0 hA)
end Formalism.L2.GlobalTheoryTheory.LemB
