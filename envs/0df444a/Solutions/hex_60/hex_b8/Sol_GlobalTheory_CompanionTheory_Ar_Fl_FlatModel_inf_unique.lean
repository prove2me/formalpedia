-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.inf_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:41.997057+00:00
-- url     : https://prove2.me/submissions/16024765-c75b-4d25-9da7-b69e9f97219f

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ : FrameFn Xo c} {a : c.F}
namespace GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
theorem _root_.solution {N N' : LogNorms c.F} (h : HasNorms U τ φ N) (h' : HasNorms U τ φ N') (s : c.F →+* ℂ)
    (y : Sp ℂ ⟶ Xo.XF c) (v w Γ Δ) (h1 : IsFramed U τ s y v w)
    (h2 : IsHodgeGram Xo.univ.t.G Xo.univ.t.PP.L (under y) v Γ)
    (h3 : IsHodgeGram Xo.univ.t.G Xo.univ.t.PP.L (under y) w Δ) : N.inf s = N'.inf s :=
  (h.1 s y v w Γ Δ h1 h2 h3).symm.trans (h'.1 s y v w Γ Δ h1 h2 h3)
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
