-- Prove2me | solution 1 for GlobalTheory.T.filter_weight_mem_of_tate_graded_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:12:08.542172+00:00
-- url     : https://prove2.me/submissions/52d1de51-05a1-4463-b98b-337c311ee624

import Mathlib
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateWeightGraded
import Mathlib
import Definitions.hex_4d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateWeightGradedStatement
import Theorems.hex_c9.hex_ea.Thm_GlobalTheory_tate_weight_graded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {C σ Γ : Type} [Field C] [Group Γ] [MulSemiringAction Γ C] (χ : Γ →* Cˣ), (∀ m : ℤ, m ≠ 0 → ∀ a : C, (∀ g : Γ, g • a = ((χ g ^ m : Cˣ) : C) * a) → a = 0) → ∀ (w : σ → ℤ) (J : Submodule C (σ →₀ C)), (∀ g : Γ, ∀ φ ∈ J, ∃ ψ ∈ J, ∀ m, ψ m = ((χ g ^ w m : Cˣ) : C) * (g • φ m)) → ∀ φ ∈ J, ∀ d : ℤ, φ.filter (fun m => w m = d) ∈ J := by
  first | exact @GlobalTheory.tate_weight_graded | exact GlobalTheory.tate_weight_graded | (intros; apply GlobalTheory.tate_weight_graded <;> assumption)
end _root_.GlobalTheory.T
