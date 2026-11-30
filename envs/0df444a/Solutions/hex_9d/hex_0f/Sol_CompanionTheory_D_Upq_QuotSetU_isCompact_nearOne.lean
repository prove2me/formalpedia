-- Prove2me | solution 1 for CompanionTheory.D.Upq.QuotSetU.isCompact_nearOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:34:47.967066+00:00
-- url     : https://prove2.me/submissions/eeedc36c-92fa-4b7e-908c-294ac64fcdd0

import Mathlib
import Definitions.hex_ee.hex_4b.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_NContract
import Definitions.hex_d7.hex_34.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_StabilizerModularFunctionTrivial
import Theorems.hex_ec.hex_ad.Thm_CompanionTheory_D_Upq_QuotSetU_entry_le_two
import Theorems.hex_52.hex_59.Thm_CompanionTheory_D_Upq_QuotSetU_isClosed_Sset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.QuotSetU
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
local notation "𝕄" => Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
namespace CompanionTheory.D.Upq.QuotSetU
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) :
    IsCompact {g : 𝕄 | g ∈ Sset k r z ∧ ∀ i j, ‖(g - 1) i j‖ ≤ 1} := by
  have hcl : IsClosed {g : 𝕄 | g ∈ Sset k r z ∧ ∀ i j, ‖(g - 1) i j‖ ≤ 1} := by
    have e : {g : 𝕄 | g ∈ Sset k r z ∧ ∀ i j, ‖(g - 1) i j‖ ≤ 1} =
        Sset k r z ∩ ⋂ i, ⋂ j, {g : 𝕄 | ‖(g - 1) i j‖ ≤ 1} := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    refine (isClosed_Sset hz hT).inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    exact isClosed_le (((continuous_apply j).comp
      ((continuous_apply i).comp (continuous_id.sub continuous_const))).norm) continuous_const
  have hB : IsCompact ((Set.pi Set.univ fun _ : Fin (2 * r + k + 1) =>
      Set.pi Set.univ fun _ : Fin (2 * r + k + 1) => Metric.closedBall (0 : ℂ) 2) : Set 𝕄) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hB.of_isClosed_subset hcl ?_
  intro g hg' i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_le_two hg'.2 i j
end CompanionTheory.D.Upq.QuotSetU
