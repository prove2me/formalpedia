-- Prove2me | solution 1 for CompanionTheory.D.Upq.Sm.hasDerivAt_Lx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T13:24:17.823572+00:00
-- url     : https://prove2.me/submissions/81553b5b-8427-4de6-aa49-91cbc24d4760

import Mathlib
import Definitions.hex_6d.hex_35.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_ModExists
import Definitions.hex_d5.hex_c1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothVec
import Definitions.hex_be.hex_03.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_IntegralMemOfIsClosed
import Theorems.hex_a6.hex_72.Thm_CompanionTheory_D_Upq_Sm_hasDerivAt_ex_neg_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
open PI CompanionTheory.D.Upq.ModEx
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
namespace CompanionTheory.D.Upq.Sm
theorem _root_.solution (X g : Mat n) {φ : Mat n → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    HasDerivAt (fun s => φ (ex X (-s) * g)) (Lx X φ (ex X (-t) * g)) t := by
  have := ((hφ.differentiable (by simp)) (ex X (-t) * g)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_ex_neg_mul X g t)
  exact this.congr_deriv (map_neg _ _)
end CompanionTheory.D.Upq.Sm
