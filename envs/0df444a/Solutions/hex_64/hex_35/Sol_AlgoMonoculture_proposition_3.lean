-- Prove2me | solution 1 for AlgoMonoculture.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:50:02.792689+00:00
-- url     : https://prove2.me/submissions/c2cee11c-77ea-4eab-9ae8-64c2c293c999

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_0c.hex_45.Def_AlgoMonoculture_Strategies

open AlgoMonoculture TwoPlayerGame

theorem div_expected {A : Type*} [Fintype A] [DecidableEq A] (i : Player) (σ τ : A → ℝ) :
    (divergenceGame A).expectedPayoff i σ τ = (∑ a, σ a) * (∑ b, τ b) - ∑ a, σ a * τ a := by
  have h : ∀ a b : A, (if a = b then (0 : ℝ) else 1) = 1 - if a = b then 1 else 0 := by
    intro a b; split_ifs <;> norm_num
  simp only [expectedPayoff, divergenceGame, h, mul_sub, mul_one, Finset.sum_sub_distrib,
    Finset.sum_mul_sum, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem div_own {A : Type*} [Fintype A] [DecidableEq A] (i : Player) (σ τ : A → ℝ) :
    (divergenceGame A).ownPayoff i σ τ = (∑ a, σ a) * (∑ b, τ b) - ∑ a, σ a * τ a := by
  cases i
  · exact div_expected _ σ τ
  · show (divergenceGame A).expectedPayoff _ τ σ = _
    rw [div_expected]; simp [mul_comm]

theorem uniform_mem {A : Type*} [Fintype A] (hn : 1 < Fintype.card A) :
    uniform A ∈ stdSimplex ℝ A := by
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 0 < Fintype.card A)
  refine ⟨fun a => ?_, ?_⟩
  · simp only [uniform]; positivity
  · simp [uniform, Finset.sum_const, Finset.card_univ]
    field_simp

theorem sum_uniform_mul {A : Type*} [Fintype A] (τ : A → ℝ) (hτ : τ ∈ stdSimplex ℝ A) :
    ∑ a, uniform A a * τ a = 1 / (Fintype.card A : ℝ) := by
  simp only [uniform, ← Finset.mul_sum, hτ.2, mul_one]

theorem exists_ge_avg {A : Type*} [Fintype A] (hn : 1 < Fintype.card A) (σ : A → ℝ)
    (hσ : σ ∈ stdSimplex ℝ A) : ∃ a, 1 / (Fintype.card A : ℝ) ≤ σ a := by
  by_contra h
  push_neg at h
  have hne : (Finset.univ : Finset A).Nonempty := Finset.univ_nonempty_iff.2
    (Fintype.card_pos_iff.1 (by omega))
  have := Finset.sum_lt_sum_of_nonempty hne (fun a _ => h a)
  rw [hσ.2] at this
  simp [Finset.sum_const, Finset.card_univ] at this
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 0 < Fintype.card A)
  field_simp at this
  linarith

theorem point_mem {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    (fun b => if b = a then (1 : ℝ) else 0) ∈ stdSimplex ℝ A := by
  refine ⟨fun b => ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A)
    (i : Player) :
    uniform A ∈ stdSimplex ℝ A ∧
    (∀ τ ∈ stdSimplex ℝ A, (divergenceGame A).ownPayoff i (uniform A) τ = ((Fintype.card A : ℝ) - 1) / (Fintype.card A : ℝ)) ∧
    (∀ σ ∈ stdSimplex ℝ A, ∀ c : ℝ, (divergenceGame A).Guarantees i σ c →
      c ≤ ((Fintype.card A : ℝ) - 1) / (Fintype.card A : ℝ)) := by
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 0 < Fintype.card A)
  refine ⟨uniform_mem hn, fun τ hτ => ?_, fun σ hσ c hc => ?_⟩
  · rw [div_own, sum_uniform_mul τ hτ, (uniform_mem hn).2, hτ.2]
    field_simp
  · obtain ⟨a, ha⟩ := exists_ge_avg hn σ hσ
    have := hc _ (point_mem a)
    rw [div_own, hσ.2, (point_mem a).2] at this
    simp [mul_ite] at this
    rw [sub_div, div_self hpos.ne']
    linarith
