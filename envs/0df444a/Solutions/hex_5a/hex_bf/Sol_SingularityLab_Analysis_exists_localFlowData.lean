-- Prove2me | solution 1 for SingularityLab.Analysis.exists_localFlowData
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:20:05.024908+00:00
-- url     : https://prove2.me/submissions/c9784fa2-8254-48cd-9d24-1f58171efade

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Theorems.hex_66.hex_6b.Thm_SingularityLab_Analysis_exists_forward
import Theorems.hex_7b.hex_22.Thm_SingularityLab_Analysis_exists_local_setup
import Theorems.hex_3c.hex_cb.Thm_SingularityLab_Analysis_hasDerivWithinAt_glue

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis

section




namespace SingularityLab.Analysis

open Set Metric NNReal Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]



variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}





/-- Backward existence from `t₀` to `a` (time reflection of `exists_forward`). -/
private theorem exists_backward (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc a t₀, HasDerivWithinAt α (A t (α t)) (Icc a t₀) t := by
  have hA' : ContinuousOn (fun s => -A (-s)) (Icc (-b) (-a)) := by
    refine (hA.comp continuousOn_neg fun s hs => ?_).neg
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨α, hα0, hα⟩ :=
    exists_forward hA' (t₀ := -t₀) ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ x₀
  refine ⟨fun t => α (-t), by simpa using hα0, fun t ht => ?_⟩
  have hmaps : MapsTo (fun s : ℝ => -s) (Icc a t₀) (Icc (-t₀) (-a)) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := (hα (-t) (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
  simpa [Function.comp_def] using h1

/-- **Linear ODE existence on `[a,b]`** with initial time anywhere in `[a,b]`. -/
private theorem exists_linearODE_Icc (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (A t (α t)) (Icc a b) t := by
  obtain ⟨α₁, h₁0, h₁⟩ := exists_backward hA ht₀ x₀
  obtain ⟨α₂, h₂0, h₂⟩ := exists_forward hA ht₀ x₀
  refine ⟨fun s => if s ≤ t₀ then α₁ s else α₂ s, by simp [h₁0], ?_⟩
  exact hasDerivWithinAt_glue ht₀.1 ht₀.2 h₁ h₂ (h₁0.trans h₂0.symm)



end SingularityLab.Analysis

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]



/-- Existence of the bundle: the common local flow and its linearization along every solution. -/
private theorem __p2m_sourceProof_a3b81130f0a9a2e3 {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ (R r T C : ℝ) (α : F → ℝ → F) (L' : ℝ≥0) (Y : F → ℝ → F →L[ℝ] F),
      LocalFlowData f W x₀ t₀ R r T C α L' Y := by
  obtain ⟨R, hR, r, hr, T, hT, C, hC, hRW, hrR, hCb, α, hα, L', hL'⟩ :=
    exists_local_setup hW hf hx₀ t₀
  have hDf : ContinuousOn (fderiv ℝ f) W := hf.continuousOn_fderiv_of_isOpen hW le_rfl
  have ht₀ : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨by linarith, by linarith⟩
  have hY : ∀ x : F, ∃ β : ℝ → F →L[ℝ] F, x ∈ closedBall x₀ r →
      β t₀ = ContinuousLinearMap.id ℝ F ∧ ∀ t ∈ Icc (t₀ - T) (t₀ + T),
        HasDerivWithinAt β ((fderiv ℝ f (α x t)).comp (β t)) (Icc (t₀ - T) (t₀ + T)) t := by
    intro x
    by_cases hx : x ∈ closedBall x₀ r
    · have hcα : ContinuousOn (α x) (Icc (t₀ - T) (t₀ + T)) := fun t ht =>
        ((hα x hx).2 t ht).1.continuousWithinAt
      have hA : ContinuousOn (fun t => ContinuousLinearMap.compL ℝ F F F (fderiv ℝ f (α x t)))
          (Icc (t₀ - T) (t₀ + T)) := by
        refine (ContinuousLinearMap.compL ℝ F F F).continuous.comp_continuousOn ?_
        exact hDf.comp hcα fun t ht => hRW ((hα x hx).2 t ht).2
      obtain ⟨β, hβ0, hβ⟩ := exists_linearODE_Icc hA ht₀ (ContinuousLinearMap.id ℝ F)
      exact ⟨β, fun _ => ⟨hβ0, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose Y hYp using hY
  exact ⟨R, r, T, C, α, L', Y,
    { isOpen := hW, c1 := hf, hR := hR, hr := hr, hT := hT, hC := hC, hRW := hRW, hrR := hrR,
      hCb := hCb, init := fun x hx => (hα x hx).1,
      deriv := fun x hx t ht => ((hα x hx).2 t ht).1,
      mem := fun x hx t ht => ((hα x hx).2 t ht).2, lip := hL',
      Yinit := fun x hx => (hYp x hx).1, Yderiv := fun x hx => (hYp x hx).2 }⟩

namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}















end LocalFlowData

end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_a3b81130f0a9a2e3) := @SingularityLab.Analysis.__p2m_sourceProof_a3b81130f0a9a2e3
