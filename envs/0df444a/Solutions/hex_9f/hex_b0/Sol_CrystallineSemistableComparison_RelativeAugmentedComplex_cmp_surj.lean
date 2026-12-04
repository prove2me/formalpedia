-- Prove2me | solution 1 for CrystallineSemistableComparison.RelativeAugmentedComplex.cmp_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:28.470851+00:00
-- url     : https://prove2.me/submissions/0819c029-3f68-4f8a-9633-0a936286528f

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
import Theorems.hex_d5.hex_fc.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_ov_eq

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
theorem _root_.solution {p q : ℕ} (g : ∀ c : ComposableArrows C q,
    Cn ((Functor.const (Over (π.obj (c.obj 0)))).obj (F.obj (c.obj (Fin.last q)))) p) :
    ∃ f : Cn (relCn π F q) p, ∀ c, cmp π F f c = g c := by
  refine ⟨fun i x => g (x ⋙ StructuredArrow.proj _ _) (ov i (x.obj 0).hom), fun c => funext fun s => ?_⟩
  change g c (ov (s ⋙ Over.forget _) ((s.obj (Fin.last p)).hom ≫ π.map (c.map (𝟙 0)))) = g c s
  rw [c.map_id, π.map_id, Category.comp_id, ov_eq]
end CrystallineSemistableComparison.RelativeAugmentedComplex
