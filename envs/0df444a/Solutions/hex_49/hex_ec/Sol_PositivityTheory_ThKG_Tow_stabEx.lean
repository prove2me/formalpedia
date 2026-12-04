-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.stabEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:32:35.41142+00:00
-- url     : https://prove2.me/submissions/08f7348d-bf34-4de8-ade1-1901452e45fd

import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_63.hex_ea.Def_Development_WeilBound_ThetaLifts_TowerModels_StabCpt
import Definitions.hex_81.hex_4b.Def_Development_WeilBound_ThetaLifts_TowerModels_StabEx
import Theorems.hex_dd.hex_fa.Thm_PositivityTheory_ThKG_Tow_Stab_exists_haar_idele
import Theorems.hex_17.hex_22.Thm_PositivityTheory_ThKG_Tow_Stab_exists_haar_of_isCompact
import Theorems.hex_9b.hex_81.Thm_PositivityTheory_ThKG_Tow_Stab_isCompact_stabK
import Theorems.hex_1b.hex_e6.Thm_PositivityTheory_ThKG_Tow_Stab_isStab_stabK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace PositivityTheory.ThKG.Tow
theorem _root_.solution : StabEx := by
  intro F E _ _ _ _ _ σ B n X r s hB hX
  obtain ⟨μK, hμK⟩ := Stab.exists_haar_of_isCompact (Stab.stabK (σ := σ) B X) (Stab.isCompact_stabK hB hX)
  obtain ⟨μ, hμ⟩ := Stab.exists_haar_idele (F := F) (E := E)
  exact ⟨_, μK, μ, Stab.isStab_stabK B X, Stab.isCompact_stabK hB hX, hμK, hμ⟩
end PositivityTheory.ThKG.Tow
