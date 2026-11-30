-- Prove2me | solution 1 for PI.OmLocU.Red.ov_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:12:28.993388+00:00
-- url     : https://prove2.me/submissions/ac276355-96eb-4818-b105-75ff7eafbb3c

import Mathlib
import Definitions.hex_f6.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfSpan
import Definitions.hex_2f.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ThetaSpanHolds
import Theorems.hex_3c.hex_1b.Thm_PI_OmLocU_smul_eq_sc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.Red
theorem _root_.solution (a : v.adicCompletionIntegers F) (y : Fv F v ⊗[F] E) :
    a • y = sc (E := E) v (a : Fv F v) * y := by
  rw [← smul_eq_sc]; rfl
end PI.OmLocU.Red
