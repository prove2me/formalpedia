-- Prove2me | solution 1 for CrystallineSemistableComparison.RelativeAugmentedComplex.cmp_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:02:37.75634+00:00
-- url     : https://prove2.me/submissions/9d5d68fe-40e5-49e3-a84b-1375816a998f

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
import Theorems.hex_86.hex_0d.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_st_w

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
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.RelativeAugmentedComplex
variable {R : Type} [CommRing R]
variable {C : Type u} [Category.{v} C] {I : Type t} [Category.{t'} I] (π : C ⥤ I) (F : C ⥤ ModuleCat.{w} R)
namespace CrystallineSemistableComparison.RelativeAugmentedComplex
theorem _root_.solution {p q : ℕ} (f g : Cn (relCn π F q) p) (h : ∀ c, cmp π F f c = cmp π F g c) : f = g := by
  funext i x
  have key : ∀ f : Cn (relCn π F q) p, @Eq (F.obj (x.obj (Fin.last q)).right) (f i x)
      (cmp π F f (x ⋙ StructuredArrow.proj _ _) (ov i (x.obj 0).hom)) := fun f => by
    refine mkS_congr π F (f i) (x ⋙ StructuredArrow.proj _ _) (a := fun k => (x.obj k).hom)
      (a' := fun k => (i.map (𝟙 _) ≫ (x.obj 0).hom) ≫ π.map (x.map (homOfLE (Fin.zero_le k))).right)
      (st_w π (x ⋙ StructuredArrow.proj _ _) _) (funext fun k => ?_)
    rw [i.map_id, Category.id_comp]
    exact (StructuredArrow.w _).symm
  exact (key f).trans ((congrFun (h _) _).trans (key g).symm)
end CrystallineSemistableComparison.RelativeAugmentedComplex
