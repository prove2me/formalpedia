-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.eq_spMap_zero_of_evalPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:24:08.317128+00:00
-- url     : https://prove2.me/submissions/d8298326-4948-43a1-b8ca-b9fa8cb9b8c5

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Theorems.hex_cf.hex_f5.Thm_GlobalTheory_WeierstrassCurve_eq_ptHom_evalPt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus RelAmple powOver)
open GlobalTheory.TangentOrigin GlobalTheory.LBGerm
open GlobalTheory
open GlobalTheory.WeierstrassCurve
open LB
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
variable {W}
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution {A : Type} [CommRing A] {x : Sp A ⟶ scheme W} {ρ : R →+* A}
    (hx : x ≫ toSpec W = spMap ρ) (h : ⊤ ≤ x ⁻¹ᵁ originOpen W)
    (hz : evalPt x _ h (originParam W) = 0) : x = spMap ρ ≫ zero W := by
  have hw : evalPt x _ h (ratioOn W _ 1 (originOpen_le W) 2) = 0 := by
    have := congrArg (evalPt x _ h) (ratioOn_mul_originCofactor (originOpen_le W))
    rw [map_mul, map_pow, hz, zero_pow three_ne_zero] at this
    exact ((isUnit_originCofactor le_rfl).map (evalPt x _ h)).mul_left_eq_zero.1 this
  obtain ⟨hP, e⟩ := eq_ptHom_evalPt hx (originOpen_le W) h (P := ![0, 1, 0]) fun j => by
    fin_cases j
    · exact hz
    · exact (congrArg _ (ratioOn_self _)).trans (map_one _)
    · exact hw
  exact e.trans (SpecMap_zero W ρ).symm
end GlobalTheory.WeierstrassCurve
