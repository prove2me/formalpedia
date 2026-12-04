-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_S3_proof_ea0dc3275662
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:31:34.262067+00:00
-- url     : https://prove2.me/submissions/7acf9868-d528-48dc-93d8-738aee84e636

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_00.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_UnitChartOperator
import Theorems.hex_8c.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_smooth_0ac6a7c275c4
import Theorems.hex_f6.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_isPotential_24ccbbf0e1d3
import Theorems.hex_2d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_int_cons_59e2cc1bd9f0
import Theorems.hex_6f.hex_18.Thm_ReciprocityTheory_AnForm_M_byPartsSymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (GroundTheory.Heights₂.Heights.NumbersDVR.MRing ι ℂ)} {e : ℕ}
namespace GroundTheory.Heights₂.Heights.Inter
namespace S3
theorem _root_.solution : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.S3.Statement := by
  intro K _ _ ι _ P e L v w _ hR hL hv hw
  have key : ∀ R : Res ι P (e + 1), R.int (Fin.cons w fun j => logH (L j)) v =
      R.int (Fin.cons v fun j => logH (L j)) w := by
    intro R
    rw [res_int_cons R hw, res_int_cons R hv]
    exact byPartsSymm R.atlas _ _ (res_smooth R hv) (res_smooth R hw) _
      fun i => res_isPotential R (hL i)
  unfold zInt
  rw [dif_pos hR, dif_pos hR]
  exact key _
end S3
end GroundTheory.Heights₂.Heights.Inter
