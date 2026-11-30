-- Prove2me | solution 1 for GlobalTheory.RepModule.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:17:55.634187+00:00
-- url     : https://prove2.me/submissions/8d3bcc34-7a2b-4841-ae68-fcb3d614d92e

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_5e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepBasisCharpoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.RepModule
variable {R Λ n : Type} [CommRing R] [Ring Λ] [Algebra R Λ] [Fintype n] [DecidableEq n]
  (ρ : Λ →ₐ[R] Matrix n n R)
namespace GlobalTheory.RepModule
theorem _root_.solution (a : Λ) (v : Rep ρ) : a • v = (ρ a *ᵥ (v : n → R) : n → R) := rfl
end GlobalTheory.RepModule
