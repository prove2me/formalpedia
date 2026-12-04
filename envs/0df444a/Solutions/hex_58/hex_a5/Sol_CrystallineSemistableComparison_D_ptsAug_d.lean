-- Prove2me | solution 1 for CrystallineSemistableComparison.D.ptsAug_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:37:25.43324+00:00
-- url     : https://prove2.me/submissions/2d5d33b7-dc78-49da-afbc-30059843a682

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Theorems.hex_bd.hex_9d.Thm_CrystallineSemistableComparison_D_d_aug_zero
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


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
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
universe w₁
namespace CrystallineSemistableComparison.D
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    (F : C ⥤ ModuleCat.{w} R) (A : C) (x : F.obj A) :
    CH.d (CH.elF (CH.pts j A) (j ⋙ F)) 0 (CH.ptsAug j F A x) = 0 :=
  d_aug_zero _ _ (fun {X Y} φ y => by
    change (F.map (j.map φ.1)).hom ((F.map X.2).hom y) = (F.map Y.2).hom y
    rw [← ModuleCat.comp_apply, ← F.map_comp]
    exact congrArg (fun g => (F.map g).hom y) φ.2) x
end CrystallineSemistableComparison.D
