-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_hasDerivAt_pw_63244d473c9a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:26:21.970194+00:00
-- url     : https://prove2.me/submissions/0f290e99-9167-482c-91b9-41ec6738359c

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
import Theorems.hex_eb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_base_pos_6b4ce51a1ddc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform
noncomputable section
open GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
namespace GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
theorem _root_.solution {Y : ℝ} (hY : 0 < Y) (a : ℂ) (t : ℝ) :
    HasDerivAt (pw Y a) (-a * pw Y (a + 1) t * ((2 * t : ℝ) : ℂ)) t := by
  have hq : HasDerivAt (fun u : ℝ ↦ u ^ 2 + Y ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (Y ^ 2)
  have h0 : ((t ^ 2 + Y ^ 2 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (base_pos hY t)
  have := (Complex.hasStrictDerivAt_cpow_const (c := -a) h0).hasDerivAt.comp t hq.ofReal_comp
  have e1 : pw Y a = (fun z : ℂ ↦ z ^ (-a)) ∘ fun y : ℝ ↦ ((y ^ 2 + Y ^ 2 : ℝ) : ℂ) := rfl
  have e2 : -a * pw Y (a + 1) t * ((2 * t : ℝ) : ℂ) =
      -a * ((t ^ 2 + Y ^ 2 : ℝ) : ℂ) ^ (-a - 1) * ((2 * t : ℝ) : ℂ) := by
    rw [pw, neg_add']
  rw [e1, e2]
  exact this
end GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
