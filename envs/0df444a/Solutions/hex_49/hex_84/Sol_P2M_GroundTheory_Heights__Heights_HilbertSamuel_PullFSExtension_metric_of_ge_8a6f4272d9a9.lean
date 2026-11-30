-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_metric_of_ge_8a6f4272d9a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:09.619158+00:00
-- url     : https://prove2.me/submissions/3b0fae36-8666-4411-844e-6cf8a52acaf9

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
import Theorems.hex_92.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_gfac_of_ge_cc271c7a8c85
import Theorems.hex_d5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_metric_rho_d656b103c8a4
import Theorems.hex_e6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_normSqE_pos_5cb9d9b38f7b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
variable {κ : Type} [Fintype κ] {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
theorem _root_.solution (e : Fin (D + 1) → Ix κ) {δ : ℝ} (hδ : 0 < δ) {z : Ix κ → ℂ} (hz : z ≠ 0)
    (hr : δ / 2 ≤ ratio e z) : (metric e δ).ρ z = Real.sqrt (normSqE (pr e z)) := by
  rw [metric_rho, gfac_of_ge hδ hr, ← Real.sqrt_mul (normSqE_pos hz).le, ratio,
    mul_div_cancel₀ _ (normSqE_pos hz).ne']
end GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
