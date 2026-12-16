-- Prove2me | solution 1 for OpenProblems.QEDM044.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T09:03:05.205941+00:00
-- url     : https://prove2.me/submissions/c2d41a1c-8627-4ec8-8b9c-c5ae5d340edd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a4.hex_54.Def_QED_M044
import Theorems.hex_05.hex_5c.Thm_OpenProblems_QEDM044Aux_symbolic_dynamics

set_option autoImplicit false
open OpenProblems.QEDM044

/-- The two-symbol horseshoe child implies positive topological entropy of the
double pendulum on every energy level above the minimum: the `2^n` coding points
form an `(n, ε)`-separated set, so `exp((log 2) n) = 2^n ≤ |S|`. -/
theorem solution : Claim := by
  intro E hE φ hφ
  rcases OpenProblems.QEDM044Aux.symbolic_dynamics E hE φ hφ with ⟨ε, hε, hx⟩
  refine ⟨ε, hε, Real.log 2, Real.log_pos (by norm_num), ?_⟩
  intro T₀
  obtain ⟨n, hn⟩ := exists_nat_ge T₀
  refine ⟨(n : ℝ), hn, ?_⟩
  rcases hx n with ⟨x, hxlevel, hsep⟩
  let S : Finset State := Finset.univ.image x
  have hdist_self : ∀ z : State, dist4 z z = 0 := by
    intro z
    simp [dist4]
  have hinj : Function.Injective x := by
    intro w w' hxx
    by_contra hne
    rcases hsep w w' hne with ⟨k, hk, hgt⟩
    rw [hxx] at hgt
    have hz : dist4 (φ (k : ℝ) (x w')) (φ (k : ℝ) (x w')) = 0 := hdist_self _
    rw [hz] at hgt
    linarith
  have hS : S.card = 2 ^ n := by
    dsimp [S]
    rw [Finset.card_image_of_injective Finset.univ hinj]
    simp
  refine ⟨S, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
    exact hxlevel w
  · rw [hS]
    have h2 : Real.exp (Real.log 2 * (n : ℝ)) = (2 : ℝ) ^ n := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2]
    norm_num [Nat.cast_pow]
  · intro z hz w hw hzw
    rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
    have hne' : a ≠ b := by
      intro h
      apply hzw
      rw [h]
    rcases hsep a b hne' with ⟨k, hk, hgt⟩
    refine ⟨(k : ℝ), ⟨?_, ?_⟩, le_of_lt hgt⟩
    · positivity
    · exact_mod_cast (Nat.le_of_lt hk)
