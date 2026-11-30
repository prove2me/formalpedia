-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_descend_proj_b55d4e262852
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:36:28.674214+00:00
-- url     : https://prove2.me/submissions/1b4b8030-60c9-41e4-b7fd-071cac03cb14

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Theorems.hex_17.hex_45.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_eq_smul_of_proj_eq_a0a71f3ea644
import Theorems.hex_9f.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_logRatio_smul_9d6174dfae99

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {P : Ideal (MRing ι)} {a : K → ℤ} {F : ((Σ k, ι k) → ℂ) → ℝ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
theorem _root_.solution
    (hF : ∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z)
    {w : (Σ k, ι k) → ℂ} (hw : w ∈ mcPts P) : descend P a F (proj w) = logRatio a F w := by
  have h : ∃ z ∈ mcPts P, proj z = proj w := ⟨w, hw, rfl⟩
  rw [descend, dif_pos h]
  obtain ⟨hz, hzw⟩ := h.choose_spec
  obtain ⟨c, hc, e⟩ := eq_smul_of_proj_eq hw.1 hzw
  calc logRatio a F h.choose = logRatio a F (torusSmul c h.choose) := (logRatio_smul hF hz hc).symm
    _ = logRatio a F w := by rw [← e]
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
