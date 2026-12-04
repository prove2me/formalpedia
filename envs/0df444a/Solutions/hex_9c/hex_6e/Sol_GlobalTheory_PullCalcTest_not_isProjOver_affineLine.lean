-- Prove2me | solution 1 for GlobalTheory.PullCalcTest.not_isProjOver_affineLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:37.404998+00:00
-- url     : https://prove2.me/submissions/dbfe0c5b-e8b7-4f5f-8fd8-46a6d606305f

import Mathlib
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_25.hex_a2.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsProjOverAffineLine
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PullCalcTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.PullCalcTest
theorem _root_.solution (R : Type) [CommRing R] [Nontrivial R] :
    ¬ IsProjOver (spMap (Polynomial.C : R →+* Polynomial R)) := fun h => by
  have hp := projProper R _ _ h
  have hf : IsFinite (spMap (Polynomial.C : R →+* Polynomial R)) :=
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨hp, inferInstance⟩
  have h2 := (IsFinite.SpecMap_iff _).1 hf
  exact Polynomial.not_finite (R := R) (RingHom.finite_algebraMap.1 h2)
end GlobalTheory.PullCalcTest
