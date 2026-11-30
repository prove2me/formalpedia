-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.inv_div_pow_mul_prod_pow_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:26:04.61548+00:00
-- url     : https://prove2.me/submissions/e268921b-af53-4f02-bf6b-d0f0cd3816d3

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
theorem _root_.solution {P Q X : K} (hQ : Q ≠ 0) (e : ℕ) :
    ((Q / P) ^ e)⁻¹ * (X * (P * Q) ^ e) = X * (P ^ e * P ^ e) := by
  rw [← inv_pow, inv_div, div_pow, mul_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero e hQ)]; ring
end Formalism.L2.PairingIndexBounds.Rec
