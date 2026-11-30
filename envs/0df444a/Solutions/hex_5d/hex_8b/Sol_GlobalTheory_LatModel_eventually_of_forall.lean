-- Prove2me | solution 1 for GlobalTheory.LatModel.eventually_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:10:27.156149+00:00
-- url     : https://prove2.me/submissions/ef05aac7-fb43-4ae8-a5d8-d3d0ef2cc929

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal
open GlobalTheory GlobalTheory.LatModel
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
namespace GlobalTheory.LatModel
theorem _root_.solution {P : Subring ℂ → Prop} (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k]
    (h : ∀ R, IsPlaceOver l lam k R → P R) : Eventually l lam P :=
  ⟨k, inferInstance, h⟩
end GlobalTheory.LatModel
