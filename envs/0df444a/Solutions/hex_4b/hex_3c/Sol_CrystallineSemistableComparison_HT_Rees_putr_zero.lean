-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Rees.putr_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:25:30.715997+00:00
-- url     : https://prove2.me/submissions/bfd08c9b-cb4a-4526-9c13-5430b910d457

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmpPutSucc
import Definitions.hex_a9.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CmpPutrNe
import Theorems.hex_8d.hex_cd.Thm_CrystallineSemistableComparison_HT_Rees_cmp_putr
import Theorems.hex_c6.hex_2d.Thm_CrystallineSemistableComparison_HT_Rees_cmp_putr_ne
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_CompanionTheory_ReesDown_cochain_ext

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
open CategoryTheory Polynomial
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.Rees
open CH B GlobalTheory.CompanionTheory.ReesDown
variable {R : Type} [CommRing R] {D : Type u} [Category.{v} D] {F : D ⥤ ModuleCat.{w} R} (Ψ : Flt F)
theorem solution (r j : ℕ) : putr Ψ r j 0 = 0 := by
  refine cochain_ext Ψ fun r' => ?_
  by_cases h : r' = r
  · subst h
    rw [cmp_putr, map_zero]; rfl
  · rw [cmp_putr_ne Ψ h]; rfl
