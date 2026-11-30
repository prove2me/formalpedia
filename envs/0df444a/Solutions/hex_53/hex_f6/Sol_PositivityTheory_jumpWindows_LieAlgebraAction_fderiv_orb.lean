-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LieAlgebraAction.fderiv_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:24:12.778565+00:00
-- url     : https://prove2.me/submissions/36a015fb-7f1c-448c-93ad-a3c8530ffcdb

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
import Theorems.hex_7a.hex_b1.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_orb_unit
import Theorems.hex_1f.hex_88.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_hasFDerivAt_orb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LieAlgebraAction
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace PositivityTheory.jumpWindows.LieAlgebraAction
theorem _root_.solution (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {v : X} {D : LieI ι a →L[ℝ] X}
    (hD : HasFDerivAt (orb ρ v) D (oneI ι a)) {M : LieI ι a} (hM : IsUnit (Matrix.of M))
    {κ : Type} [Fintype κ] (b : Module.Basis κ ℝ (LieI ι a)) :
    fderiv ℝ (orb ρ v) M = ∑ i, ((LinearMap.toContinuousLinearMap (b.coord i)).comp
      (Ring.inverse (lm M))).smulRight (orb ρ (D (b i)) M) := by
  rw [(hasFDerivAt_orb ρ hD hM).fderiv]
  ext1 Z
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← b.sum_repr (Ring.inverse (lm M) Z)]
  rw [map_sum, map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, orb_unit ρ _ hM]
  rfl
end PositivityTheory.jumpWindows.LieAlgebraAction
