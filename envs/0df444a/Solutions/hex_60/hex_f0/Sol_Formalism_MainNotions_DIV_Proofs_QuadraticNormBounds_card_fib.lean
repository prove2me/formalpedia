-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.card_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:28:12.899886+00:00
-- url     : https://prove2.me/submissions/8ccaf55d-9a48-4eba-b30f-f10cd23adfcf

import Mathlib
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology Asymptotics
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
variable (K : Type) [Field K] [NumberField K]
namespace Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
theorem _root_.solution (k : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) k).toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card _ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) k),
    ← Nat.card_coe_set_eq]
  rfl
end Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
