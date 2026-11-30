-- Prove2me | solution 1 for GlobalTheory.T.abs_discr_eq_sq_of_unramified_cmExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:31.842139+00:00
-- url     : https://prove2.me/submissions/ac31bfdb-1f8e-4814-a106-1c2c5f94f089

import Mathlib
import Definitions.hex_41.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsDiscrEqSqOfUnramifiedCmExtension
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsDiscrEqSqOfUnramifiedCmExtensionStatement
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_SnMass_VolN_abs_discr_eq_abs_discr_sq_of_unramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → Algebra.FormallyUnramified (𝓞 F) (𝓞 E) → |(discr E : ℝ)| = |(discr F : ℝ)| ^ 2 := by
  first | exact @GlobalTheory.SnMass.VolN.abs_discr_eq_abs_discr_sq_of_unramified | exact GlobalTheory.SnMass.VolN.abs_discr_eq_abs_discr_sq_of_unramified | (intros; apply GlobalTheory.SnMass.VolN.abs_discr_eq_abs_discr_sq_of_unramified <;> assumption)
end _root_.GlobalTheory.T
