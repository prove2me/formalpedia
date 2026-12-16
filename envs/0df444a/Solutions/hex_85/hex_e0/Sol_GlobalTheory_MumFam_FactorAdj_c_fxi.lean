-- Prove2me | solution 1 for GlobalTheory.MumFam.FactorAdj.c_fxi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:22:20.057576+00:00
-- url     : https://prove2.me/submissions/ea7bab66-47d5-4610-913b-8272c7342326

import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_0c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CFxi
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam
noncomputable section
open GlobalTheory GlobalTheory.MumFam GlobalTheory.MumFam.FactorAdj
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}
namespace GlobalTheory.MumFam.FactorAdj
theorem _root_.solution (F : Factor D D') (y : D.X) : D'.c (F.f • F.xi y) = D.c y ≫ F.inc ≫ F.o.onB.act F.f := by
  rw [F.o.c_lin, F.c_xi, Category.assoc]
end GlobalTheory.MumFam.FactorAdj
