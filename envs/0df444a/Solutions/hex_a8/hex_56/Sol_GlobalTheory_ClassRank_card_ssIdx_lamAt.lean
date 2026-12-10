-- Prove2me | solution 1 for GlobalTheory.ClassRank.card_ssIdx_lamAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:08:00.101539+00:00
-- url     : https://prove2.me/submissions/a9740e20-20cc-4cd2-9775-868c1c998540

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_e3.hex_b8.Thm_Formalism_L2_G_Model_card_ssIdx
import Theorems.hex_d6.hex_b3.Thm_Formalism_L2_G_Model_toNat_antitone
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_6a.hex_32.Thm_Formalism_MainNotions_Pf14_weylDim_dual
import Theorems.hex_9f.hex_6a.Thm_Formalism_MainNotions_Pf14_weylDim_shift
import Theorems.hex_b7.hex_00.Thm_Formalism_MainNotions_TestSideCounting_dGT_weylDim
import Theorems.hex_0b.hex_1a.Thm_Formalism_MainNotions_TestSideCounting_nuOf_cast
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_62.hex_fe.Thm_P2M_Formalism_L2_G_Model_lamAt_antitone__79f2ef5b24bd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
noncomputable section
open GlobalTheory GlobalTheory.ClassRank
namespace GlobalTheory.ClassRank
theorem _root_.solution {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hdom : IsDominant lam0) (s : Fin n') :
    Nat.card (ssIdx (m + 1) (m + 1) (nuOf (lamAt lam0 s))) = Nat.card (ssIdx (m + 1) (m + 1) (nuOf (lam0 s))) := by
  have key : ∀ lam : Fin (m + 1) → ℤ, Antitone lam →
      ((Nat.card (ssIdx (m + 1) (m + 1) (nuOf lam)) : ℕ) : ℚ) = Formalism.CountingSumsFrames.weylDim (m + 1) lam := by
    intro lam hlam
    rw [card_ssIdx, Formalism.MainNotions.TestSideCounting.dGT_weylDim _ _ (fun a b hab => by exact_mod_cast toNat_antitone lam hlam hab)]
    have : (fun t => ((nuOf lam t : ℕ) : ℤ)) = fun t => lam t + (-lam (Fin.last m)) :=
      funext (Formalism.MainNotions.TestSideCounting.nuOf_cast lam hlam)
    rw [this, Formalism.MainNotions.Pf14.weylDim_shift]
  apply Nat.cast_injective (R := ℚ)
  rw [key _ (lamAt_antitone' lam0 hdom s), key _ (hdom s)]
  unfold lamAt
  split_ifs
  · rfl
  · exact Formalism.MainNotions.Pf14.weylDim_dual _ _
end GlobalTheory.ClassRank
