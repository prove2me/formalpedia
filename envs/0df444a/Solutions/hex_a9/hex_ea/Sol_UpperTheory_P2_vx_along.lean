-- Prove2me | solution 1 for UpperTheory.P2.vx_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:49:09.340356+00:00
-- url     : https://prove2.me/submissions/f267e7a0-1ee1-4d02-8e90-52663c1fb0b1

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E E' : Spc} {p r : ℕ} {T V : Scheme.{0}}
namespace UpperTheory.P2
theorem _root_.solution {N : ℕ} (x : Sx (Dv N) r T) (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk r) (k) :
    vx (x.along θ) k = vx x (θ.toOrderHom k) := rfl
end UpperTheory.P2
