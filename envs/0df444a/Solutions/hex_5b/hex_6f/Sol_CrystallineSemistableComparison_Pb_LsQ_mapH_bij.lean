-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.LsQ.mapH_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:22:36.474106+00:00
-- url     : https://prove2.me/submissions/13b15de6-53f7-4045-a77a-eb7e93f6c394

import Mathlib
import Definitions.hex_fd.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_Functor
import Definitions.hex_df.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompareQuotientBijectiveStatement
import Definitions.hex_d3.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_BijCov
import Definitions.hex_da.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTransStatement
import Definitions.hex_1e.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoZeroSub
import Theorems.hex_6b.hex_7e.Thm_CrystallineSemistableComparison_Pb_LsQ_mapH_comp
import Theorems.hex_e9.hex_76.Thm_CrystallineSemistableComparison_Pb_LsQ_mapH_eq_self
import Theorems.hex_62.hex_ba.Thm_CrystallineSemistableComparison_Pb_LsQ_hinv_left
import Theorems.hex_eb.hex_0c.Thm_CrystallineSemistableComparison_Pb_LsQ_hinv_right
import Theorems.hex_a9.hex_5b.Thm_CrystallineSemistableComparison_P_mapH_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.Pb.LsQ
theorem _root_.solution {K L : Cx.{1} R} (φ : Cx.Hom K L (RingHom.id R)) (h : ∀ i, Function.Bijective (φ.f i)) (j : ℕ) :
    Function.Bijective (φ.mapH j) := by
  refine ⟨Function.LeftInverse.injective (g := (hinv φ h).mapH j) fun x => ?_,
    Function.RightInverse.surjective (g := (hinv φ h).mapH j) fun y => ?_⟩
  · rw [← mapH_comp]; exact mapH_eq_self _ (hinv_left φ h) j x
  · rw [← mapH_comp]; exact mapH_eq_self _ (hinv_right φ h) j y
end CrystallineSemistableComparison.Pb.LsQ
