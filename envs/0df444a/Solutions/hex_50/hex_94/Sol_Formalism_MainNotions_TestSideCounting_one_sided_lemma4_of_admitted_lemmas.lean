-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.one_sided_lemma4_of_admitted_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:30.812973+00:00
-- url     : https://prove2.me/submissions/a073e856-8f5d-4a9f-b502-e7c8949200a4

import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Theorems.hex_7e.hex_e0.Thm_Formalism_MainNotions_TestSideCounting_restGeomU
import Theorems.hex_ab.hex_1e.Thm_Formalism_MainNotions_TestSideCounting_restDivMU
import Theorems.hex_39.hex_d2.Thm_Formalism_MainNotions_TestSideCounting_one_sided_lemma4_of_interfaces
import Theorems.hex_bb.hex_21.Thm_Formalism_MainNotions_G_symbolGeneratorData_generator_pair_conditions_of_admitted
import Theorems.hex_58.hex_83.Thm_Formalism_MainNotions_G_symbolGeneratorData_generator_path_homogeneous_holds
import Theorems.hex_94.hex_6b.Thm_Formalism_MainNotions_G_symbolGeneratorData_restModel
import Theorems.hex_ee.hex_72.Thm_Formalism_MainNotions_G_symbolGeneratorData_restMon
import Theorems.hex_c9.hex_4a.Thm_Formalism_MainNotions_G_symbolGeneratorData_restPh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : ∃ C : ℝ, 1 ≤ C ∧ ∀ D : Formalism.BasicNotions.D7, StandardMonomialSpanBis D → PathPairCorrespondence D → admB2 D → admB3 D → CoefficientValuationLemma D → LargePrimeLengthVanishing D →
    OneSidedLemma4 D C (C + 1) C := by
  by_cases hE : FieldMultidegreeDivisibility
  · obtain ⟨C, hC, hD⟩ := restDivMU hE
    exact ⟨C, hC, fun D hA3 hB1 hB2 hB3 hC1 _ => one_sided_lemma4_of_interfaces D C (C + 1) C restModel (hD restGeomU)
      (generator_pair_conditions_of_admitted D hA3 hB1) (generator_path_homogeneous_holds D hB2 hB3 hC1) (restMon D) restPh⟩
  · exact ⟨1, le_rfl, fun D _ _ _ _ _ h => absurd h hE⟩
end Formalism.MainNotions.TestSideCounting
