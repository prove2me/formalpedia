-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ConeRes.logDer_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:55.660537+00:00
-- url     : https://prove2.me/submissions/193ca3b0-98ea-4fc4-ae9f-592545fe133e

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}
theorem solution (D : Derivation K (AddMonoidAlgebra K (Fin d →₀ ℤ))
    (AddMonoidAlgebra K (Fin d →₀ ℤ))) (m : Fin d →₀ ℤ) :
    logDer D m = single (-m) 1 * D (single m 1) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
