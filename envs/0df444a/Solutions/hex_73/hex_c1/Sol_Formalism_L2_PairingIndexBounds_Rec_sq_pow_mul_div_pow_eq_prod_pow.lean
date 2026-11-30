-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.sq_pow_mul_div_pow_eq_prod_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:26:18.778052+00:00
-- url     : https://prove2.me/submissions/377a2214-775a-46cf-b6a5-988e56f90ca4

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
theorem _root_.solution {P Q X : K} (hP : P ≠ 0) (e : ℕ) : X * (P ^ e * P ^ e) * (Q / P) ^ e = X * (P * Q) ^ e := by
  rw [div_pow, mul_pow, mul_div_assoc', div_eq_iff (pow_ne_zero e hP)]; ring
end Formalism.L2.PairingIndexBounds.Rec
