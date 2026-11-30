-- Prove2me | solution 1 for GlobalTheory.ThetaTransform.thV_eq_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:47:58.557526+00:00
-- url     : https://prove2.me/submissions/c036f178-2dc9-4a46-876f-47a196197ed4

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Theorems.hex_b5.hex_42.Thm_GlobalTheory_ThetaTransform_schr_eq_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaTransform
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
variable [Invertible (2 : AF F)] (ψ : AddChar (AF F) ℂ)
namespace GlobalTheory.ThetaTransform
theorem _root_.solution (Φ : (Fin N → AF F) → ℂ) (w : VA F N) : thV ψ Φ w = th (rho ψ (half F N) w.1 w.2 Φ) := by
  rw [thV, schr_eq_rho]
  rfl
end GlobalTheory.ThetaTransform
