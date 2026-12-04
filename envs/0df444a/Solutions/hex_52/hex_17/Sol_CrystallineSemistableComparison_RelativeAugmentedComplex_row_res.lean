-- Prove2me | solution 1 for CrystallineSemistableComparison.RelativeAugmentedComplex.row_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:40:21.519924+00:00
-- url     : https://prove2.me/submissions/a0abe135-2d4f-4516-aef6-25bf507d7047

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
import Theorems.hex_f7.hex_83.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_terminal_res
import Theorems.hex_8e.hex_b1.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_cmp_inj
import Theorems.hex_9f.hex_b0.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_cmp_surj
import Theorems.hex_fd.hex_0a.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_cmp_d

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
theorem _root_.solution (q : ℕ) : ((relCx π F).dcx.row q).ResUpTo 1 ((relAugRow π F).ε q) := by
  have T := fun c : ComposableArrows C q => terminal_res (R := R) _ (Over.mkIdTerminal (X := π.obj (c.obj 0))) (F.obj (c.obj (Fin.last q)))
  have he : ∀ (f : Cn F q) c, cmp π F ((relAugRow π F).ε q f) c = aug _ (fun _ => LinearMap.id) (f c) := fun f c => rfl
  refine ⟨(relAugRow π F).hε q, fun f hf => funext fun c => (T c).2.1 _ (by rw [← he, hf]; rfl), fun f hf => ?_, fun n f hf => ?_⟩
  · choose g hg using fun c => (T c).2.2.1 (cmp π F f c) (by
      change d _ 0 _ = 0
      rw [← cmp_d, show d (relCn π F q) 0 f = 0 from hf]; rfl)
    exact ⟨g, cmp_inj π F _ _ fun c => by rw [he, hg, one_smul, one_smul]⟩
  · choose g hg using fun c => (T c).2.2.2 n (cmp π F f c) (by
      change d _ (n + 1) _ = 0
      rw [← cmp_d, show d (relCn π F q) (n + 1) f = 0 from hf]; rfl)
    obtain ⟨g', hg'⟩ := cmp_surj π F g
    refine ⟨g', cmp_inj π F _ _ fun c => ?_⟩
    change cmp π F (d _ n g') c = _
    rw [cmp_d, hg', one_smul]
    exact (hg c).trans (one_smul _ _)
end CrystallineSemistableComparison.RelativeAugmentedComplex
