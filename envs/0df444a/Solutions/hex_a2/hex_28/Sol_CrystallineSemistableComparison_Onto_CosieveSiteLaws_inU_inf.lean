-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:05:23.423824+00:00
-- url     : https://prove2.me/submissions/3baf348f-6ae8-4a2d-a6d3-bb79eadd8d0f

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Theorems.hex_fa.hex_5c.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.CosieveSiteLaws
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto.CosieveSiteLaws
theorem _root_.solution (q : Z ⟶ Spec (CommRingCat.of K)) (V V' : Z.Opens) (T : Thick (smFun Z q)) :
    inU q (V ⊓ V') T ↔ inU q V T ∧ inU q V' T := by
  rw [inU_iff, inU_iff, inU_iff, Scheme.Hom.preimage_inf, le_inf_iff]
end CrystallineSemistableComparison.Onto.CosieveSiteLaws
