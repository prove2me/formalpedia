-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Rees.putr_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T23:44:32.699919+00:00
-- url     : https://prove2.me/submissions/6346ab50-5963-4f71-88fa-18e6632c0343

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmpPutSucc
import Definitions.hex_a9.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CmpPutrNe
import Theorems.hex_8d.hex_cd.Thm_CrystallineSemistableComparison_HT_Rees_cmp_putr
import Theorems.hex_c6.hex_2d.Thm_CrystallineSemistableComparison_HT_Rees_cmp_putr_ne
import Theorems.hex_fd.hex_0a.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_cmp_d
import Theorems.hex_46.hex_80.Thm_GlobalTheory_CompanionTheory_CatCohProd_cochain_ext
import Theorems.hex_86.hex_f0.Thm_GlobalTheory_CompanionTheory_CatPieces_cochain_ext
import Theorems.hex_12.hex_ca.Thm_GlobalTheory_CompanionTheory_ReesDown_cmp_d
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_CompanionTheory_ReesDown_cochain_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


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
namespace CrystallineSemistableComparison.HT.Rees
theorem _root_.solution (r j : ℕ) (z : Cn (Ψ.S r).fn j) : d Ψ.rees j (putr Ψ r j z) = putr Ψ r (j + 1) (d _ j z) := by
  refine cochain_ext Ψ fun r' => ?_
  rw [cmp_d]
  by_cases h : r' = r
  · subst h
    rw [cmp_putr, cmp_putr, Mor.d_pullC]
  · rw [cmp_putr_ne Ψ h, cmp_putr_ne Ψ h, map_zero]
end CrystallineSemistableComparison.HT.Rees
