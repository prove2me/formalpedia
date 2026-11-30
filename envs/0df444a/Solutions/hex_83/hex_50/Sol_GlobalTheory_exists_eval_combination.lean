-- Prove2me | solution 1 for GlobalTheory.exists_eval_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:32.389848+00:00
-- url     : https://prove2.me/submissions/42b35400-92fb-4429-a06d-eb6e8c2227ab

import Mathlib
import Definitions.hex_6c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimFunctionalPointEvaluations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (Xt : Type) (S : Submodule ℂ (Xt → ℂ)) [FiniteDimensional ℂ S]
    (l : S →ₗ[ℂ] ℂ) :
    ∃ (n : ℕ) (x : Fin n → Xt) (c : Fin n → ℂ), ∀ f : S, l f = ∑ i, c i * (f : Xt → ℂ) (x i) := by
  let E : Xt → Dual ℂ S := fun x => (LinearMap.proj x : (Xt → ℂ) →ₗ[ℂ] ℂ).comp S.subtype
  have hE : ∀ x (f : S), E x f = (f : Xt → ℂ) x := fun _ _ => rfl
  set W : Submodule ℂ (Dual ℂ S) := Submodule.span ℂ (Set.range E) with hWdef
  have hco : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_dualCoannihilator] at hf
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext x
    have := hf (E x) (Submodule.subset_span ⟨x, rfl⟩)
    simpa [hE] using this
  have hW : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hco]
    exact Submodule.dualAnnihilator_bot
  have hl : l ∈ W := by rw [hW]; trivial
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp hl
  choose x hx using fun i => (g i).2
  refine ⟨n, x, c, fun f => ?_⟩
  rw [← hg]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hx i, hE]
end GlobalTheory
