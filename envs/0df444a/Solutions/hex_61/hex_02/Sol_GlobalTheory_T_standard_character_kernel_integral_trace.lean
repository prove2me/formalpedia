-- Prove2me | solution 1 for GlobalTheory.T.standard_character_kernel_integral_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:49:09.503711+00:00
-- url     : https://prove2.me/submissions/4f74b7b3-891f-43d9-ba2d-a5ec6e71629d

import Mathlib
import Definitions.hex_9e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterKernelIntegralTrace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_94.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterKernelIntegralTraceStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f7.hex_61.Thm_GlobalTheory_DenomTrace_trace_int_of_psi_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (t : AF F) (a : F) (ht : evI F t = 0)
    (hv : ∀ v, evFin F v t = algebraMap F (Fv F v) a) (h1 : ψ t = 1), ∃ z : ℤ, Algebra.trace ℚ F a = z := by
  first | exact @GlobalTheory.DenomTrace.trace_int_of_psi_eq_one | exact GlobalTheory.DenomTrace.trace_int_of_psi_eq_one | (intros; apply GlobalTheory.DenomTrace.trace_int_of_psi_eq_one <;> assumption)
end _root_.GlobalTheory.T
