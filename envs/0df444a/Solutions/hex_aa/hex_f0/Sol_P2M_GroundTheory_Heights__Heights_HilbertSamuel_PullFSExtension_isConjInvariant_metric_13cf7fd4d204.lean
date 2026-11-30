-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_isConjInvariant_metric_13cf7fd4d204
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:31:28.683428+00:00
-- url     : https://prove2.me/submissions/06d2ea74-150d-482d-95ae-822cf0cc7f4c

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
import Theorems.hex_aa.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_normSqE_conj_17c7092d4c4c
import Theorems.hex_fd.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_ratio_conj_9020dc62f9c1
import Theorems.hex_d5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_metric_rho_d656b103c8a4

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
theorem _root_.solution (e : Fin (D + 1) → Ix κ) (δ : ℝ) : IsConjInvariant (metric e δ) := by
  intro z
  rw [metric_rho, metric_rho, normSqE_conj, ratio_conj]
end GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
