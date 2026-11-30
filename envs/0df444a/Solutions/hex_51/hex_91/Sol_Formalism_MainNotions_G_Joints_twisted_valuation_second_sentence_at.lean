-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.twisted_valuation_second_sentence_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:51:07.273141+00:00
-- url     : https://prove2.me/submissions/8ed99831-cfec-46b9-9d34-93d2d05dc613

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_34.hex_67.Thm_Formalism_MainNotions_G_Joints_valS_le_union
import Theorems.hex_a6.hex_d8.Thm_Formalism_MainNotions_G_Joints_valS_le_diff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    Formalism.MainNotions.PlaneGramData.EnlargingLettersAtRing O := by
  intro r _ ι _ LL S
  exact ⟨fun V hV F => valS_le_union LL S V hV F, fun V d hVS hV F hF => valS_le_diff LL S V d hVS hV F hF⟩
end Formalism.MainNotions.G.Joints
