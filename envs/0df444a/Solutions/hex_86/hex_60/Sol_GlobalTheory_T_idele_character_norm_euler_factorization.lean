-- Prove2me | solution 1 for GlobalTheory.T.idele_character_norm_euler_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:28:34.108482+00:00
-- url     : https://prove2.me/submissions/27680a60-58ef-48be-9e31-19b7be5448b9

import Mathlib
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorization
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorizationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_ThK_ConeEulerChr_chr_abs_eq_finprod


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E), Continuous ν → ∀ (l : (AE F E)ˣ) (z : ℕ), (Function.mulSupport fun v : Pl F => (ν (unitAt E v l) : ℂ) * ((absE F E (unitAt E v l) : ℝ) : ℂ) ^ z).Finite ∧ (ν l : ℂ) * ((absE F E l : ℝ) : ℂ) ^ z = (ν (unitArch F E l) : ℂ) * ((absE F E (unitArch F E l) : ℝ) : ℂ) ^ z * ∏ᶠ v : Pl F, (ν (unitAt E v l) : ℂ) * ((absE F E (unitAt E v l) : ℝ) : ℂ) ^ z := by
  first | exact @GlobalTheory.ThK.ConeEulerChr.chr_abs_eq_finprod | exact GlobalTheory.ThK.ConeEulerChr.chr_abs_eq_finprod | (intros; apply GlobalTheory.ThK.ConeEulerChr.chr_abs_eq_finprod <;> assumption)
end _root_.GlobalTheory.T
