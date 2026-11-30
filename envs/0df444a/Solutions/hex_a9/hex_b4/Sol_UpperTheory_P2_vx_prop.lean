-- Prove2me | solution 1 for UpperTheory.P2.vx_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:58.911152+00:00
-- url     : https://prove2.me/submissions/fbd24c9e-062f-4573-ae03-becaa1e7d88c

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
namespace UpperTheory.P2
theorem _root_.solution {N p : ℕ} {T : Scheme.{0}} (x : Sx (Dv N) p T) {i j : Fin (p + 1)} (hij : i ≤ j) :
    ∃ u : Γ(T, ⊤)ˣ, (vx x i).1 = (u : Γ(T, ⊤)) • (vx x j).1 :=
  let c : ComposableArrows (TU N Γ(T, ⊤)) p := x
  ⟨(c.map (homOfLE hij)).1, (c.map (homOfLE hij)).2⟩
end UpperTheory.P2
