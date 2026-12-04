-- Prove2me | solution 1 for GlobalTheory.InertUnitNorm.algebraMap_mem_maximalIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:10:01.310485+00:00
-- url     : https://prove2.me/submissions/a9d952dd-d904-4881-b617-8ead4f8e5b0b

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Theorems.hex_1d.hex_e5.Thm_GlobalTheory_InertUnitNorm_mem_maximalIdeal_iff_valued_lt_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.InertUnitNorm
open IsDedekindDomain.HeightOneSpectrum Polynomial
namespace GlobalTheory.InertUnitNorm
theorem _root_.solution {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (e : 𝓞 F) :
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) e ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ↔
      e ∈ v.asIdeal := by
  rw [mem_maximalIdeal_iff_valued_lt_one, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation', valuation_lt_one_iff_mem]
end GlobalTheory.InertUnitNorm
