-- Prove2me | solution 2 for GlobalTheory.BigOn.Inhab.isDelta_orderDvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:03.902795+00:00
-- url     : https://prove2.me/submissions/caa42ee0-3309-48a4-a26d-90030a939696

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
import Theorems.hex_9b.hex_89.Thm_GlobalTheory_BigOn_Inhab_loc_pow
import Theorems.hex_1a.hex_09.Thm_GlobalTheory_BigOn_Inhab_inf_eq_one
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_f1.hex_8a.Thm_GlobalTheory_HeckeUnrTrivial_eq_one_of_val_eq_one
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_1b.hex_fc.Thm_GlobalTheory_Mem_ChiVal_val_pow_classNumber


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
theorem _root_.solution {R : Ranks} {H : Formalism.BasicNotions.Host R} {p : ℕ} {χ : HChar H.E} (h : IsDelta (H := H) p χ) :
    χ.OrderDvd (15 * classNumber H.E) := by
  have : IsTotallyComplex H.E := by
    have := H.isCMField_hostE
    infer_instance
  obtain ⟨n, hn, ho⟩ := h.fin
  have hu : ∀ v, (χ ^ 15).UnrAt v := fun v x hx => by
    rw [loc_pow]
    by_cases hv : OverP H p v
    · exact (h.ine v hv 15).2 dvd_rfl x hx
    · rw [h.unr v hv x hx, one_pow]
  have hi : ∀ k, (χ ^ 15).inf k = 1 := fun k => by
    change χ.inf k ^ 15 = 1
    rw [inf_eq_one hn ho k, one_pow]
  unfold HChar.OrderDvd
  rw [pow_mul]
  refine GlobalTheory.HeckeUnrTrivial.eq_one_of_val_eq_one _ fun v _ => ?_
  exact GlobalTheory.Mem.ChiVal.val_pow_classNumber _ hu hi v
end GlobalTheory.BigOn.Inhab
