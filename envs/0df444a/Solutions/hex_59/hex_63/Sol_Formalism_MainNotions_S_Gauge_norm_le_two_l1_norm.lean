-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.norm_le_two_l1_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:42:36.224445+00:00
-- url     : https://prove2.me/submissions/b1d7209b-4e1c-4337-9f10-121a42b1fd91

import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_30.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfL
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_S_Gauge_linT_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (t : EL ε) : ‖t‖ ≤ 2 * ∑ i, ∑ j, ‖linT ε t i j‖ := by
  set x : EuclideanSpace ℝ (Fin n × Fin n × Bool) := ((obG ε).repr.symm t).1 with hx
  have h1 : ‖t‖ = ‖x‖ := by rw [hx]; exact ((obG ε).repr.symm.norm_map t).symm
  have h2 : ‖x‖ ≤ ∑ p, ‖x p‖ := by
    rw [EuclideanSpace.norm_eq]
    calc √(∑ p, ‖x p‖ ^ 2) ≤ √((∑ p, ‖x p‖) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))
      _ = ∑ p, ‖x p‖ := Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have h3 : ∑ p, ‖x p‖ ≤ 2 * ∑ i, ∑ j, ‖linT ε t i j‖ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [Fintype.sum_bool, linT_apply]
    have hre : ‖x (i, j, false)‖ ≤ ‖unrealify x i j‖ := by
      rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm (unrealify x i j)
    have him : ‖x (i, j, true)‖ ≤ ‖unrealify x i j‖ := by
      rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm (unrealify x i j)
    linarith
  linarith
end Formalism.MainNotions.S.Gauge
