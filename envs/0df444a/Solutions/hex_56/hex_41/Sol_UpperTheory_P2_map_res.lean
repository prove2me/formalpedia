-- Prove2me | solution 1 for UpperTheory.P2.map_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:53.306033+00:00
-- url     : https://prove2.me/submissions/67fb026b-ae69-4e30-9db3-f489d813856c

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
theorem _root_.solution (f : E ⟶ E') (g : V ⟶ T) (x : Sx E p T) : (x.res g).map f = (x.map f).res g :=
  (ConcreteCategory.congr_hom ((f.app _).naturality g.op) x)
end UpperTheory.P2
