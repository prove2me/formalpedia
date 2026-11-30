-- Prove2me | solution 1 for GlobalTheory.exists_fin_span_eq_of_submodule_pi_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:37.420365+00:00
-- url     : https://prove2.me/submissions/2c426867-e2a1-48a3-8f1a-48014fec1ec8

import Mathlib
import Definitions.hex_3c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (N : ℕ) (H : Submodule ℤ (Fin N → ℤ)) :
    ∃ s : Fin N → (Fin N → ℤ), Submodule.span ℤ (Set.range s) = H := by
  classical
  have hr : Module.finrank ℤ H ≤ N := by
    have := Submodule.finrank_le H
    simpa using this
  let b := Module.finBasis ℤ H
  refine ⟨fun i => if h : i.val < Module.finrank ℤ H then (b ⟨i.val, h⟩ : Fin N → ℤ) else 0, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : i.val < Module.finrank ℤ H
    · simp [h]
    · simp [h]
  · intro x hx
    have h1 : x = ∑ j, (b.repr ⟨x, hx⟩ j) • (b j : Fin N → ℤ) := by
      have := congrArg (fun v : H => (v : Fin N → ℤ)) (b.sum_repr ⟨x, hx⟩)
      beta_reduce at this
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [h1]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨j.val, lt_of_lt_of_le j.2 hr⟩, by simp⟩
end GlobalTheory
