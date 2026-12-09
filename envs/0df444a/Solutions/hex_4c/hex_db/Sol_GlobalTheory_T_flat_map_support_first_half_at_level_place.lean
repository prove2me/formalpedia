-- Prove2me | solution 1 for GlobalTheory.T.flat_map_support_first_half_at_level_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:45.992612+00:00
-- url     : https://prove2.me/submissions/a50038b7-a686-46e1-be92-b41fe696a773

import Mathlib
import Definitions.hex_5a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapSupportFirstHalfAtLevelPlace
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_26.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapSupportFirstHalfAtLevelPlaceStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_8b.hex_36.Thm_GlobalTheory_LocMod_SuppFirst_gsupp1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), OmLoc D → FlatBF D → GlobalTheory.LocFlat.SymCollapse → GSupp1 D := by
  first | exact @GlobalTheory.LocMod.SuppFirst.gsupp1 | exact GlobalTheory.LocMod.SuppFirst.gsupp1 | (intros; apply GlobalTheory.LocMod.SuppFirst.gsupp1 <;> assumption)
end _root_.GlobalTheory.T
