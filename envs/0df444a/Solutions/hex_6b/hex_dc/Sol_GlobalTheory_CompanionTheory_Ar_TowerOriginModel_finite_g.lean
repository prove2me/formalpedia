-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOriginModel.finite_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:14.923464+00:00
-- url     : https://prove2.me/submissions/52630e2d-b664-40c8-832d-8710676c1b6c

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOriginModel
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {T : Top.RootTower (CMType H) (D.p + D.q)}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y' : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y' Sys}
namespace GlobalTheory.CompanionTheory.Ar.TowerOriginModel
theorem _root_.solution (o : RootOrigin Y' S RM Fx) : letI := o.g.toAlgebra; Module.Finite Fx.Ωf RM.Ω := by
  letI := o.g.toAlgebra
  have hd : 0 < o.Fl.deg := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hpos, _⟩ := o.Fl.generic
    exact hpos
  exact Module.finite_of_finrank_pos (by rw [o.g_deg]; exact hd)
end GlobalTheory.CompanionTheory.Ar.TowerOriginModel
