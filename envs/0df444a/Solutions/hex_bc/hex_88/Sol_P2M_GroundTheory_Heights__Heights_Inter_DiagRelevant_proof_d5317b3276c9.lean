-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagRelevant_proof_d5317b3276c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:47:36.80896+00:00
-- url     : https://prove2.me/submissions/03ee4313-5859-4eba-b0df-e459be17a8e8

import Mathlib
import Definitions.hex_7f.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagRelevant
import Definitions.hex_fc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagForms
import Definitions.hex_b6.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagRelevant
import Theorems.hex_50.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalRelevant_X_mem_ker_iff_e50bcbd76c39
import Theorems.hex_40.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalRelevant_lineVal_ne_zero_c423924a8ec9
import Theorems.hex_4e.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_exists_detE_ne_ee895c1b2f58
import Theorems.hex_a1.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_exists_dual_pair_2eb99c930643


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open DiagonalRelevant DiagonalForms
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagRelevant
theorem _root_.solution : DiagRelevant.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ _ hgen hdet ⟨i, hi⟩ a ha
  have hmap : ∀ y : Ω, y ≠ 0 → algebraMap Ω Φ y ≠ 0 := fun y hy => (map_ne_zero _).2 hy
  obtain ⟨u, hu, w, hw, huw⟩ := exists_detE_ne B i hi e
  obtain ⟨l, hl⟩ : ∃ l, δ l ≠ 0 := by
    by_contra! h
    exact huw ((Submodule.mem_bot _).1 ((Submodule.span_le (p := ⊥)).2
      (by rintro _ ⟨l, rfl⟩; simp [h l]) ((hdet i hi).2 u hu w hw)))
  obtain ⟨ψ₀, hψ₀, ψ₁, -, hne⟩ := exists_dual_pair B i hi e
  obtain ⟨k, hk⟩ : ∃ k, φ k ≠ 0 := by
    by_contra! h
    obtain ⟨c, -, hc⟩ := hgen i hi ψ₀ hψ₀
    exact hne (by simp [hc, h])
  have hv : T.lineVal e (φ k) (a 0) ≠ 0 := lineVal_ne_zero e hk (ha.transcendental 0)
  intro blk
  cases blk with
  | base => exact ⟨i, fun h => hmap _ hi ((X_mem_ker_iff _ _).1 h)⟩
  | det => exact ⟨l, fun h => hmap _ hl ((X_mem_ker_iff _ _).1 h)⟩
  | line0 => exact ⟨k, fun h => hv ((X_mem_ker_iff _ _).1 h)⟩
  | line1 => exact ⟨k, fun h => hv ((X_mem_ker_iff _ _).1 h)⟩
end DiagRelevant
end GroundTheory.Heights₂.Heights.Inter
