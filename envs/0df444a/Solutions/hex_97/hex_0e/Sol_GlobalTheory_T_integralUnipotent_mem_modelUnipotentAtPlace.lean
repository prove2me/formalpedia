-- Prove2me | solution 1 for GlobalTheory.T.integralUnipotent_mem_modelUnipotentAtPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:57:52.015543+00:00
-- url     : https://prove2.me/submissions/67f0453b-a1a0-4188-b950-a9bde045d4b7

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMemModelUnipotentAtPlace
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_6d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMemModelUnipotentAtPlaceStatement
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_SnMass_VolN_gM_mem_Nset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E) (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ), IsVolData σ J Λ P f T A s → ∀ γ ∈ GN (σ : E →+* E) J Λ P, ∀ w, gM A γ w ∈ Nset k r := by
  first | exact @GlobalTheory.SnMass.VolN.gM_mem_Nset | exact GlobalTheory.SnMass.VolN.gM_mem_Nset | (intros; apply GlobalTheory.SnMass.VolN.gM_mem_Nset <;> assumption)
end _root_.GlobalTheory.T
