-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.not_isGen_originLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:11:41.003723+00:00
-- url     : https://prove2.me/submissions/ed261eb1-db05-46bd-abcc-d0fae35cfce9

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Theorems.hex_39.hex_1b.Thm_GlobalTheory_WeierstrassCurve_originValue_originParam
import Theorems.hex_a3.hex_7f.Thm_GlobalTheory_WeierstrassCurve_existsUnique_eq_const_mul_originSec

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
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution [Nontrivial R] (t : (originLB W).Gen) : ¬ t.IsGen := by
  intro ht
  obtain ⟨c, hc, -⟩ := existsUnique_eq_const_mul_originSec W
    ⟨fun i => (t.s i).val, fun i j => congrArg Units.val (ht i j)⟩
  have h : IsUnit (originParam W) :=
    isUnit_of_mul_isUnit_right ((congrArg IsUnit (hc true)).mp (t.s true).isUnit)
  have := h.map (originValue W)
  rw [originValue_originParam] at this
  exact not_isUnit_zero this
end GlobalTheory.WeierstrassCurve
