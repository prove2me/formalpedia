-- Prove2me | solution 1 for Formalism.L2.Geo.AlgPkg.arVol_eq_of_nef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:02:08.077181+00:00
-- url     : https://prove2.me/submissions/ebad873b-229e-46a1-9d91-96d95a3df153

import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7}
open Formalism.L2.Geo.AlgPkg
variable {G : DV.Geo D.what₂.LL} {Tau : Type} [Fintype Tau] {N : ℕ} {Comp : Type} [Fintype Comp]
  (A : AlgPkg G Tau N Comp)
namespace Formalism.L2.Geo.AlgPkg
theorem _root_.solution (h : ∀ (Y : G.Var) (Lb : G.Adl Y), G.nefA Y Lb → G.arVol Y Lb = G.arTop Y Lb)
    (L : A.ALB) (hL : A.arNef L) : A.arVol L = ∑ c, A.arSelfC L c :=
  Finset.sum_congr rfl fun c _ => h _ _ (hL c)
end Formalism.L2.Geo.AlgPkg
