-- Prove2me | solution 1 for GlobalTheory.ThetaTransform.thV_schr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:51:21.480851+00:00
-- url     : https://prove2.me/submissions/9305e868-a76f-45ae-9863-a668fb6a3fbd

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Theorems.hex_3c.hex_3e.Thm_GlobalTheory_ThetaTransform_schr_schr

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
theorem _root_.solution (u : VA F N) (Φ : (Fin N → AF F) → ℂ) : thV ψ (GlobalTheory.WeilM.schr ψ u Φ) = heisV ψ u (thV ψ Φ) := by
  funext w
  rw [thV, schr_schr, heisV, thV]
  exact tsum_mul_left
end GlobalTheory.ThetaTransform
