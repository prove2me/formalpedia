-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafPLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:13:45.755027+00:00
-- url     : https://prove2.me/submissions/71919f53-babf-45b8-8e70-707ca8df1f3e

import Definitions.hex_72.hex_3e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPfB
import Definitions.hex_1a.hex_cf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPLocPf
import Theorems.hex_60.hex_20.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_pl_imageSieve_add
import Theorems.hex_0d.hex_a4.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_pl_imageSieve_smul
import Theorems.hex_e7.hex_1c.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_pl_imageSieve_zero
import Theorems.hex_19.hex_7c.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_pl_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution : LeafPLoc := by
  intro R _ U V E f g hL n
  constructor
  intro X s
  change (ULift.{1} ((E.obj n).obj (op X)) →₀ ULift.{1} R) at s
  induction s using Finsupp.induction_linear with
  | zero =>
    exact GrothendieckTopology.superset_covering _ (pl_imageSieve_zero _).ge (GrothendieckTopology.top_mem _ _)
  | add a b ha hb =>
    exact GrothendieckTopology.superset_covering _ (pl_imageSieve_add _ _ _)
      (GrothendieckTopology.intersection_covering _ ha hb)
  | single a r =>
    have e : (Finsupp.single a r : ULift.{1} ((E.obj n).obj (op X)) →₀ ULift.{1} R) =
        r • ModuleCat.freeMk (R := ULift.{1} R) a := by
      exact (Finsupp.smul_single_one a r).symm
    have h := GrothendieckTopology.superset_covering _ (pl_imageSieve_smul _ r _) (pl_gen R f g hL n X a.down)
    convert h using 2
    exact congrArg (Presheaf.imageSieve _) e
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
