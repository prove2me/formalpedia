-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfi.cechDifferential_one_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:02:46.034215+00:00
-- url     : https://prove2.me/submissions/331611f4-d2fd-41f1-b712-44db46de0f3d

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfi
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R)
namespace CrystallineSemistableComparison.Auxfi
theorem _root_.solution {A : C} (P : Powers j A) (b : F.obj P.B) :
    P.dK j F 1 ((F.map (P.ι 1 0)).hom b) = (F.map (P.ι 2 1)).hom b - (F.map (P.ι 2 0)).hom b := by
  have e0 : (F.map (P.δ 1 0)).hom ((F.map (P.ι 1 0)).hom b) = (F.map (P.ι 2 1)).hom b := by
    rw [← ModuleCat.comp_apply, ← F.map_comp, P.ιδ]; rfl
  have e1 : (F.map (P.δ 1 1)).hom ((F.map (P.ι 1 0)).hom b) = (F.map (P.ι 2 0)).hom b := by
    rw [← ModuleCat.comp_apply, ← F.map_comp, P.ιδ]; rfl
  simp [Powers.dK, sub_eq_add_neg, e0, e1]
end CrystallineSemistableComparison.Auxfi
