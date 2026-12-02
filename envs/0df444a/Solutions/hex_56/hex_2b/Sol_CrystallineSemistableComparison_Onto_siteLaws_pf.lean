-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.siteLaws_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:07:04.003215+00:00
-- url     : https://prove2.me/submissions/a2cee65d-7e85-4e87-a2d2-5323a6058f32

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Theorems.hex_18.hex_df.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_cosieve
import Theorems.hex_ca.hex_91.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_on_cosieve
import Theorems.hex_59.hex_8d.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_top
import Theorems.hex_a2.hex_28.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_inf
import Theorems.hex_01.hex_4e.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_pull
import Theorems.hex_94.hex_63.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_on_pull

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
open CosieveSiteLaws
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : SiteLaws := by
  intro K _ W Z Y q i u
  exact ⟨fun V => inU_cosieve q V, on_cosieve q i, fun T => inU_top q T, fun V V' T => inU_inf q V V' T,
    fun V T => inU_pull q u V T, fun T => on_pull q i u T⟩
end CrystallineSemistableComparison.Onto
