-- Prove2me | solution 1 for GlobalTheory.T.local_operator_inverse_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:31.613307+00:00
-- url     : https://prove2.me/submissions/efa62c3b-fb0b-4806-a9fb-07be4414063f

import Mathlib
import Definitions.hex_ae.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocal
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocalStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_73.hex_55.Thm_GlobalTheory_LocOpInv_isLocOp_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (e : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)), IsLocOp e →
    Set.BijOn e (schA F κ : Set ((κ → AF F) → ℂ)) (schA F κ : Set ((κ → AF F) → ℂ)) →
    ∃ e' : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ), IsLocOp e' ∧ ∀ Φ ∈ schA F κ, e' (e Φ) = Φ := by
  first | exact @GlobalTheory.LocOpInv.isLocOp_inv | exact GlobalTheory.LocOpInv.isLocOp_inv | (intros; apply GlobalTheory.LocOpInv.isLocOp_inv <;> assumption)
end _root_.GlobalTheory.T
