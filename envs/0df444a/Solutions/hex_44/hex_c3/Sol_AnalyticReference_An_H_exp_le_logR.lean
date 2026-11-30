-- Prove2me | solution 1 for AnalyticReference.An.H.exp_le_logR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:08:48.891129+00:00
-- url     : https://prove2.me/submissions/f50b4cb4-a475-4512-88fc-bdd788149621

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An.H
theorem _root_.solution {t : Fin n → ℂ} (ht : ‖t‖ < 1) (h : ∀ i : Fin n, (i : ℕ) < a → t i ≠ 0) :
    Real.exp 1 ≤ logR a t := by
  unfold logR
  have hs : 0 ≤ ∑ i : Fin n, if (i : ℕ) < a then Real.log (1 / ‖t i‖ ^ 2) else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs with hi
    · apply Real.log_nonneg
      have h1 : ‖t i‖ ≤ ‖t‖ := norm_le_pi_norm t i
      have h2 : 0 < ‖t i‖ := norm_pos_iff.mpr (h i hi)
      rw [le_div_iff₀ (by positivity), one_mul]
      nlinarith
    · exact le_rfl
  linarith
end AnalyticReference.An.H
