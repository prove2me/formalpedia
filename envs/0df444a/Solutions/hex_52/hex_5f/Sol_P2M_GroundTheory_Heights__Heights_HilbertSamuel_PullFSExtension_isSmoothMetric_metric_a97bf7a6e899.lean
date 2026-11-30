-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_isSmoothMetric_metric_a97bf7a6e899
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:32.238733+00:00
-- url     : https://prove2.me/submissions/a01a35bf-3110-4cdd-a9a7-e7eb1ca8a4c9

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
import Theorems.hex_78.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiff_normSqE_a4ac01339e0a
import Theorems.hex_26.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiffAt_ratio_30447269e2cc
import Theorems.hex_e6.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiff_gfac_4e7c96f84d25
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
theorem _root_.solution (e : Fin (D + 1) → Ix κ) {δ : ℝ} (hδ : 0 < δ) :
    IsSmoothMetric (metric e δ) := by
  intro z hz
  have hz' : z ≠ 0 := hz
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => Real.sqrt (normSqE y)) z :=
    contDiff_normSqE.contDiffAt.sqrt (normSqE_pos hz').ne'
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => gfac δ (ratio e y)) z :=
    (contDiff_gfac hδ).contDiffAt.comp z (contDiffAt_ratio e hz')
  exact h1.mul h2
end GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
