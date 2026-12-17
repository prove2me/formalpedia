-- Prove2me | solution 1 for GlobalTheory.T.gaussProperty_codimOne_chart_heightOnePrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:42.090652+00:00
-- url     : https://prove2.me/submissions/328f704e-21b9-442d-9e5e-a88f5602e1ae

import Mathlib
import Definitions.hex_90.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrime
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_ed.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrimeStatement
import Theorems.hex_fb.hex_17.Thm_GlobalTheory_Desc_GaussPt_gaussAt_vert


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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (σ : Setup) (x : Sp σ.R) (z : (σ.C x).G.left), Vert (σ.C x).G.hom (σ.ρ x σ.f) z → GaussAt (GlobalTheory.Desc.cst (σ.C x).G.hom) ((σ.C x).G.hom z).asIdeal (σ.θ x) (σ.W (spMap (σ.ρ x) ((σ.C x).G.hom z))) (regSet z) ∧ (σ.θ x) ⁻¹' (regSet z) = σ.W (spMap (σ.ρ x) ((σ.C x).G.hom z)) := by
  first | exact @GlobalTheory.Desc.GaussPt.gaussAt_vert | exact GlobalTheory.Desc.GaussPt.gaussAt_vert | (intros; apply GlobalTheory.Desc.GaussPt.gaussAt_vert <;> assumption)
end _root_.GlobalTheory.T
