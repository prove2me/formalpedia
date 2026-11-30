-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.div_pow_mul_prod_pow_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:25:54.137083+00:00
-- url     : https://prove2.me/submissions/4025e41d-5bb6-4a8f-8081-d7f050128d71

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution {P Q X : K} (hP : P ≠ 0) (e : ℕ) : (Q / P) ^ e * (X * (P * Q) ^ e) = X * (Q ^ e * Q ^ e) := by
  rw [div_pow, mul_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero e hP)]; ring
end Formalism.L2.PairingIndexBounds.Rec
