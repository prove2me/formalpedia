-- Prove2me | solution 2 for GlobalTheory.BigOn.Inhab.isDelta_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:02:50.425554+00:00
-- url     : https://prove2.me/submissions/2a3e69ea-2b32-4a12-a25f-a31a2bbf8bf5

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_5c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedCmTypeHeckeCharOnHost
import Definitions.hex_bc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveCharacterOfIsCyclic
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_2e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMuZeroCharactersOfSplitTypePrimesAl
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_2d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostDeltaCharacterInertialOrderFifteenExists
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_fa.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValPowClassNumber
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_41.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistPlacesAboveK
import Theorems.hex_47.hex_60.Thm_GlobalTheory_BigOn_Inhab_isDelta_orderDvd
import Theorems.hex_7f.hex_99.Thm_GlobalTheory_Mem_ChiVal_mem_of_pow_eq_one
import Theorems.hex_24.hex_47.Thm_GlobalTheory_NormOneChar_mem_of_pow_eq_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Inhab
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem.Chr
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BigOn.Inhab
theorem _root_.solution {R : Ranks} {H : Formalism.BasicNotions.Host R} {p : ℕ} {χ : HChar H.E} (h : IsDelta (H := H) p χ)
    {M : IntermediateField ℚ ℂ} (hz : ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta (15 * classNumber H.E) ∈ M) (x) :
    ((χ.1 x : ℂˣ) : ℂ) ∈ M := by
  refine GlobalTheory.NormOneChar.mem_of_pow_eq_one (Nat.mul_pos (by norm_num) (classNumber_pos _)) hz ?_
  have h1 : (χ.1 x) ^ (15 * classNumber H.E) = 1 := congrArg (fun ξ : HChar H.E => ξ.1 x) (isDelta_orderDvd h)
  rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
end GlobalTheory.BigOn.Inhab
