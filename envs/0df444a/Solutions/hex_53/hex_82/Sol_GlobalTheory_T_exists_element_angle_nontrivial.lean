-- Prove2me | solution 1 for GlobalTheory.T.exists_element_angle_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:44:44.341617+00:00
-- url     : https://prove2.me/submissions/61d56f9e-3442-47b9-98db-8c936e63a610

import Mathlib
import Definitions.hex_1b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivial
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivialStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ca.hex_29.Thm_GlobalTheory_CMArg_exists_ne_zero_arg_pow_ne_one
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (τ : E →+* ℂ) (κ : ℕ), 0 < κ → ∃ ξ : E, ξ ≠ 0 ∧ (τ ξ / (‖τ ξ‖ : ℂ)) ^ κ ≠ 1 := by
  first | exact @GlobalTheory.CMArg.exists_ne_zero_arg_pow_ne_one | exact GlobalTheory.CMArg.exists_ne_zero_arg_pow_ne_one | (intros; apply GlobalTheory.CMArg.exists_ne_zero_arg_pow_ne_one <;> assumption)
end _root_.GlobalTheory.T
