-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_hormander_hyp_d0af7a21f640
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:12.14073+00:00
-- url     : https://prove2.me/submissions/4ebec962-294d-4d10-b3d7-8212890542ab

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution :
    IsAlgCover (flatAtlas 1) ∧
    (∀ j, (flatAtlas 1).SmoothOn ((flatAtlas 1).chart j).source (exPhiA.φ j)) ∧
    (∀ j k, ∀ x ∈ ((flatAtlas 1).chart j).source ∩ ((flatAtlas 1).chart k).source,
      exPhiA.φ j x = exPhiA.φ k x + Real.log (‖(trivLB (flatAtlas 1)).g j k x‖ ^ 2)) ∧
    (∀ j, ∀ y ∈ ((flatAtlas 1).chart j).target, ∀ w : Fin 1 → ℂ,
      0 ≤ levi (exPhiA.φ j ∘ ((flatAtlas 1).chart j).symm) y w) ∧
    (∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (exOne j ∘ ((flatAtlas 1).chart j).symm)
      ((flatAtlas 1).chart j).target) ∧
    (∀ j k, ∀ x ∈ ((flatAtlas 1).chart j).source ∩ ((flatAtlas 1).chart k).source,
      exOne j x = jac (flatAtlas 1) j k x * (trivLB (flatAtlas 1)).g j k x * exOne k x) ∧
    (∀ j, ∀ x ∉ ((flatAtlas 1).chart j).source, exOne j x = 0) ∧
    (∀ j, ∀ y ∈ ((flatAtlas 1).chart j).target, ∀ ξ : Fin 1 → ℂ,
      ‖∑ l, dbarC (exOne j ∘ ((flatAtlas 1).chart j).symm) y l * starRingEnd ℂ (ξ l)‖ ^ 2 ≤
        (0 : ℝ) * levi (exPhiA.φ j ∘ ((flatAtlas 1).chart j).symm) y ξ) := by
  refine ⟨isAlgCover_flat 1, exPhiA.smooth, fun j k x _ => ?_, exPhiA.psh, fun j => ?_,
    fun j k x _ => by simp [exOne, jac_flat, trivLB], fun j x hx => absurd (by simp) hx,
    fun j y _ ξ => ?_⟩
  · simp [exPhiA, trivLB]
  · exact contDiffOn_const
  · have h1 : (exOne j ∘ ((flatAtlas 1).chart j).symm) = fun _ => (1 : ℂ) := rfl
    simp only [dbarC]
    rw [h1]
    simp
end GroundTheory.Heights₂.Heights.EffectiveHS
