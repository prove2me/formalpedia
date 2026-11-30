-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.slC_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:03:02.032864+00:00
-- url     : https://prove2.me/submissions/26879660-906b-4086-ba36-a195f5aac2d6

import Mathlib
import Definitions.hex_34.hex_66.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EvLApply
import Definitions.hex_81.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlCTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Q : Par D} {M : ℕ} (S : SharpGeo Q M) (i : Fin D.R.m)
namespace GlobalTheory.CompanionTheory.Ar.Rec
theorem _root_.solution {up : RW D} (B : MbarIn S i up) (Z : Cmp S i) :
    Tendsto (fun s => B.top Z s / (((Dn D : ℝ) + 1) * B.dg Z s)) (𝓝[>] 0) (𝓝 (slC S i B Z)) :=
  tendsto_nhds_limUnder (B.conv Z)
end GlobalTheory.CompanionTheory.Ar.Rec
