-- Prove2me | solution 1 for GlobalTheory.CutAtGood.lenUnit_natCast_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:32:07.666196+00:00
-- url     : https://prove2.me/submissions/6d77db97-ec05-44d4-aa3e-68588f70a8ec

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePartitionsPermStatement
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_9a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeLocus
import Theorems.hex_5a.hex_2a.Thm_Formalism_MainNotions_N_l_not_unit
import Theorems.hex_ca.hex_31.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_addVal_int
import Theorems.hex_cd.hex_70.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_not_unit
import Theorems.hex_dc.hex_95.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_lenUnit_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
open Polynomial
open GlobalTheory GlobalTheory.CutAtGood
namespace GlobalTheory.CutAtGood
theorem _root_.solution {D : D7} (i : D.nd.Loc) (n : ℕ) (hn : n ≠ 0) :
    lenUnit (O := D.nd.O i) (D.nd.l i) (D.nd.O i ⧸ Ideal.span {(n : D.nd.O i)}) ≤ (padicValNat (D.nd.l i) n : ℚ) := by
  have := D.nd.lPrime i
  have h := Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.addVal_int (O := D.nd.O i) (D.nd.l i) (Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.l_not_unit D.nd i) (n : ℤ)
    (by exact_mod_cast hn)
  rw [Int.cast_natCast, padicValInt.of_nat] at h
  rw [Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.lenUnit_span D.nd i h]
end GlobalTheory.CutAtGood
