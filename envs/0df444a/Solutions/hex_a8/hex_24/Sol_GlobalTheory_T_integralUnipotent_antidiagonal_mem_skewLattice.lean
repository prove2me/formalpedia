-- Prove2me | solution 1 for GlobalTheory.T.integralUnipotent_antidiagonal_mem_skewLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:57:50.894843+00:00
-- url     : https://prove2.me/submissions/532f3385-e881-41e0-a35a-b799f6db0c71

import Mathlib
import Definitions.hex_32.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentAntidiagonalMemSkewLattice
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_b2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentAntidiagonalMemSkewLatticeStatement
import Theorems.hex_b3.hex_51.Thm_GlobalTheory_SnMass_VolN_IntG_antidiag_mem_skewLat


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E) (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ), IsVolData σ J Λ P f T A s → ∀ γ ∈ GN (σ : E →+* E) J Λ P, ∀ a : Fin r, (∀ w, (gM A γ w (eI k r a) (esI k r a)).re = 0) → (fun w => (gM A γ w (eI k r a) (esI k r a)).im) ∈ skewLat (σ : E →+* E) (dInv E (2 * (r - a.val))) (s a ^ 2) := by
  first | exact @GlobalTheory.SnMass.VolN.IntG.antidiag_mem_skewLat | exact GlobalTheory.SnMass.VolN.IntG.antidiag_mem_skewLat | (intros; apply GlobalTheory.SnMass.VolN.IntG.antidiag_mem_skewLat <;> assumption)
end _root_.GlobalTheory.T
