-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fdl_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:08.425129+00:00
-- url     : https://prove2.me/submissions/31606d41-15c7-4f30-887b-404d82d4618a

import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Definitions.hex_47.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacobianLeExp
import Definitions.hex_50.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdScale
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Definitions.hex_53.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdLowerA
import Theorems.hex_00.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_fdl_lint_pi_ofReal
import Theorems.hex_de.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_fdl_cgauss
import Theorems.hex_dd.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_fdl_cgauss_int
import Theorems.hex_c3.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_fdl_wab_zero_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) :
    ∫⁻ y : PCoord ε → ℂ, ENNReal.ofReal (Real.exp (-Qf (0 : Fin n → ℝ) y)) = ENNReal.ofReal (PiW ε 0) := by
  have hw : ∀ ab : PCoord ε, 0 < wab (0 : Fin n → ℝ) ab.1.1 ab.1.2 := fdl_wab_zero_pos
  have h1 : ∀ y : PCoord ε → ℂ, Real.exp (-Qf (0 : Fin n → ℝ) y) =
      ∏ ab, Real.exp (-(wab (0 : Fin n → ℝ) ab.1.1 ab.1.2 * ‖y ab‖ ^ 2)) := by
    intro y
    rw [Qf, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [h1]
  rw [MeasureTheory.volume_pi]
  rw [fdl_lint_pi_ofReal (E := fun _ : PCoord ε => ℂ) (μ := fun _ => volume)
    (fun (ab : PCoord ε) (x : ℂ) => Real.exp (-(wab (0 : Fin n → ℝ) ab.1.1 ab.1.2 * ‖x‖ ^ 2)))
    (fun ab => fdl_cgauss_int (hw ab)) (fun _ _ => (Real.exp_pos _).le)]
  rw [PiW, ENNReal.ofReal_prod_of_nonneg (fun ab _ => (div_pos Real.pi_pos (hw ab)).le)]
  exact Finset.prod_congr rfl fun ab _ => by rw [fdl_cgauss (hw ab)]
end ReciprocityTheory.ChartRestriction.DS
