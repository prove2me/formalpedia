-- Prove2me | solution 1 for FullPathSCC.theorem_A_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:28:31.277576+00:00
-- url     : https://prove2.me/submissions/8f6fded0-bf31-4b6a-84c4-c8d7555db38c

import Mathlib
import Definitions.hex_72.hex_ea.Def_FullPathSCC_Model
import Definitions.hex_0d.hex_62.Def_FullPathSCC_Model_obj
import Definitions.hex_b0.hex_54.Def_FullPathSCC_Model_fullPathUtility
import Theorems.hex_17.hex_e1.Thm_FullPathSCC_eq_A_9_bellman_solution
import Theorems.hex_d4.hex_af.Thm_FullPathSCC_eq_A_10_verification

open FullPathSCC Model

theorem solution {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (M : Model S) (hM : M.Standing) :
    ∃ (V : ℕ → State S → ℝ) (φ : ℕ → State S → ℝ × ℝ),
      (∀ x : State S, M.InBox x → V M.N x = M.h x.1 x.2.1 x.2.2) ∧
      (∀ t < M.N, ∀ x : State S, M.InBox x →
        IsGreatest {r | ∃ a, AdmissibleAction x a ∧ r = M.obj t (V (t + 1)) x a} (V t x)) ∧
      (∃ B : ℝ, ∀ t ≤ M.N, ∀ x : State S, M.InBox x → |V t x| ≤ B) ∧
      (∀ t < M.N, ∀ x : State S, M.InBox x →
        AdmissibleAction x (φ t x) ∧ M.obj t (V (t + 1)) x (φ t x) = V t x) ∧
      (∀ t ≤ M.N, ∀ x : State S, M.InBox x →
        M.PlanAdmissible t x (M.markovPlan t x φ) ∧
        M.fullPathUtility t x (M.markovPlan t x φ) = V t x ∧
        ∀ π : Plan S, M.PlanAdmissible t x π → M.fullPathUtility t x π ≤ V t x) ∧
      (∃ Φ : ℝ → State S → ℝ × ℝ, ∀ t < M.N, ∀ x : State S, M.InBox x →
        φ t x = Φ (M.k * M.β ^ t) x) := by
  obtain ⟨V, φ, hterm, _hcont, hbell, hbdd, hφ⟩ := FullPathSCC.eq_A_9_bellman_solution M hM
  have hver := FullPathSCC.eq_A_10_verification M hM V φ hterm hbell hφ
  have hkt_anti : StrictAnti (fun t : ℕ => M.k * M.β ^ t) := by
    intro a b hab
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hM.β_pos hM.β_lt_one hab) hM.k_pos
  have hkt_inj : Function.Injective (fun t : ℕ => M.k * M.β ^ t) := hkt_anti.injective
  classical
  let Φ : ℝ → State S → ℝ × ℝ := fun r x =>
    if h : ∃ t : ℕ, M.k * M.β ^ t = r then φ (Classical.choose h) x else (0, 0)
  refine ⟨V, φ, hterm, hbell, hbdd, hφ, hver, ⟨Φ, ?_⟩⟩
  intro t _ x _
  have hex : ∃ s : ℕ, M.k * M.β ^ s = M.k * M.β ^ t := ⟨t, rfl⟩
  have hchoose : Classical.choose hex = t := hkt_inj (Classical.choose_spec hex)
  dsimp only [Φ]
  rw [dif_pos hex, hchoose]
