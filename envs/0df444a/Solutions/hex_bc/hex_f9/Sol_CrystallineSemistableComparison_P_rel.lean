-- Prove2me | solution 1 for CrystallineSemistableComparison.P.rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:45:37.509092+00:00
-- url     : https://prove2.me/submissions/9a6a0a06-194e-4836-a819-cedb39eff9ac

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
import Theorems.hex_52.hex_17.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_row_res
import Theorems.hex_85.hex_b8.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_col_upTo
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_22.hex_26.Thm_CrystallineSemistableComparison_P_dc_map_col
import Theorems.hex_4d.hex_45.Thm_CrystallineSemistableComparison_P_dc_row
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg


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
open CrystallineSemistableComparison.RelativeAugmentedComplex
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {I : Type t} [Category.{t'} I] {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R} (π : C ⥤ I) (m : Mor F F' (RingHom.id R)) (s : R) (n : ℕ), (∀ i, ∀ q ≤ n + 1, UpTo s ((relMor π m i).pull q)) → UpTo (s ^ (2 * n + 3)) (m.pull n) := by
  intro R _ C _ C' _ I _ F F' π m s n h
  have h1 := CrystallineSemistableComparison.P.dc_row (relAugRow π F) 1 (row_res π F) n
  have h2 := CrystallineSemistableComparison.P.dc_row (relAugRow (m.G ⋙ π) F') 1 (row_res _ F') n
  have h3 := CrystallineSemistableComparison.P.dc_map_col (relHom π m) s n fun p q hpq => col_upTo π m s p q fun i => h i q (by omega)
  rw [one_pow] at h1 h2
  have h4 := (CrystallineSemistableComparison.P.upTo_alg _ _ _ _).1 h1 h3
  have e : (relHom π m).tot.mapH n ∘ₗ (relAugRow π F).edge.mapH n = (relAugRow (m.G ⋙ π) F').edge.mapH n ∘ₗ m.pull n := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ n).1 x
    refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun p => funext fun q => ?_)))
    change (relHom π m).f p q ((relCx π F).dcx.sgl 0 n ((relAugRow π F).ε n a) p q) =
      (relCx (m.G ⋙ π) F').dcx.sgl 0 n ((relAugRow (m.G ⋙ π) F').ε n (m.pullC n a)) p q
    by_cases hpq : p = 0 ∧ q = n
    · obtain ⟨rfl, rfl⟩ := hpq
      rw [DCx.sgl_self, DCx.sgl_self]; rfl
    · rw [DCx.sgl_ne _ _ (by omega), DCx.sgl_ne _ _ (by omega), map_zero]
  rw [e] at h4
  have h5 := (CrystallineSemistableComparison.P.upTo_alg _ _ _ _).2.2.1 h2 h4
  rwa [one_mul, one_mul] at h5
end CrystallineSemistableComparison.P
