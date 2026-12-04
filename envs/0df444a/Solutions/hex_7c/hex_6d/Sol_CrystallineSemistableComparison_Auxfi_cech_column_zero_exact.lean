-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfi.cech_column_zero_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:14:26.638903+00:00
-- url     : https://prove2.me/submissions/dc4373d8-168d-4976-8af1-d2cedbb4f1dd

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion
import Theorems.hex_8f.hex_68.Thm_CrystallineSemistableComparison_Auxfi_exact_one
import Theorems.hex_d7.hex_57.Thm_CrystallineSemistableComparison_P_initial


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
  (F : C ⥤ ModuleCat.{w} R) {A : C} (P : Powers j A)
namespace CrystallineSemistableComparison.Auxfi
theorem _root_.solution (t0 : T) (g : P.B ⟶ j.obj t0) (hg : ∀ (t : T) (y : P.B ⟶ j.obj t), ∃! φ : t0 ⟶ t, g ≫ j.map φ = y)
    (q : ℕ) (s : R) :
    ExactUpTo s ((cx (elF (cech (pmap j P) 0) (j ⋙ F))).d q) ((cx (elF (cech (pmap j P) 0) (j ⋙ F))).d (q + 1)) :=
  exact_one ((CrystallineSemistableComparison.P.initial (elF (cech (pmap j P) 0) (j ⋙ F)) _ (init0 j P t0 g hg)).2.2.2 q) s
end CrystallineSemistableComparison.Auxfi
