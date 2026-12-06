-- Prove2me | solution 1 for TimeSpaceMA.parameter_bounds
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:51:03.108559+00:00
-- url     : https://prove2.me/submissions/140eb813-ffe1-4d59-b4f2-3b876774f2b0

import Mathlib
import Definitions.hex_65.hex_ea.Def_TimeSpaceMA_timeSpaceE

namespace TimeSpaceMA

namespace PBProof

theorem parameter_bounds (T N S : ℝ) (hT : 1 ≤ T) (hS : 1 ≤ S) (hN : S ^ 2 ≤ N)
    (hE : timeSpaceE T N S < T) :
    let E := timeSpaceE T N S
    let H := N ^ (1 / 2 : ℝ)
    let K := E / S
    let B := T * S / E
    let A := T / E
    let C := E ^ 3 / (T ^ 2 * S ^ 2)
    let D := A * C
    K * S = E ∧ D * B * S = E ∧ A * C * B * S = E ∧ K ^ 2 / (A * D) = E ∧ B * H * K / C ≤ E ∧
      A * B * H ≤ E ∧ N ≤ E ∧
      (T ^ (3 / 4 : ℝ) * N ^ (1 / 8 : ℝ) * S ^ (1 / 2 : ℝ)) ^ (4 / 5 : ℝ) *
          (T ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) * S ^ (1 / 6 : ℝ)) ^ (1 / 5 : ℝ) =
        T ^ (2 / 3 : ℝ) * N ^ (7 / 30 : ℝ) * S ^ (13 / 30 : ℝ) ∧
      T ^ (2 / 3 : ℝ) * N ^ (7 / 30 : ℝ) * S ^ (13 / 30 : ℝ) ≤ E ∧
      1 ≤ A ∧ C * B * S ≤ E ∧ B * H ≤ E ∧
      (A * B ≤ H → N * (A * B) ^ (1 / 4 : ℝ) ≤ E) ∧
      (H ≤ A * B → A * B * N ^ (5 / 8 : ℝ) ≤ E) ∧
      B ≤ T ^ (1 / 4 : ℝ) * S ^ (1 / 2 : ℝ) * N ^ (-(1 / 8) : ℝ) ∧
      T ^ (1 / 4 : ℝ) * S ^ (1 / 2 : ℝ) * N ^ (-(1 / 8) : ℝ) ≤ T ^ (1 / 4 : ℝ) * S ^ (1 / 4 : ℝ) ∧
      ∀ ω' : ℝ, 0 ≤ ω' →
        T * H * B ^ ω' ≤ T ^ (1 + ω' / 4) * H * S ^ (ω' / 4) := by
  intro E H K B A C D
  have hK : K = E / S := rfl
  have hB : B = T * S / E := rfl
  have hA : A = T / E := rfl
  have hC : C = E ^ 3 / (T ^ 2 * S ^ 2) := rfl
  have hD : D = A * C := rfl
  have hH : H = N ^ (1 / 2 : ℝ) := rfl
  have hTpos : 0 < T := by linarith
  have hSpos : 0 < S := by linarith
  have hNpos : 0 < N := by nlinarith
  have hEN : N ≤ E := le_max_left _ _
  have hEP : T ^ (3 / 4 : ℝ) * N ^ (1 / 8 : ℝ) * S ^ (1 / 2 : ℝ) ≤ E :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hEQ : T ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) * S ^ (1 / 6 : ℝ) ≤ E :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hEpos : 0 < E := lt_of_lt_of_le hNpos hEN
  have hET : E < T := hE
  clear_value E H K B A C D
  subst hK hB hA hD hC hH
  obtain ⟨t, rfl⟩ : ∃ t, T = Real.exp t := ⟨Real.log T, (Real.exp_log hTpos).symm⟩
  obtain ⟨s, rfl⟩ : ∃ s, S = Real.exp s := ⟨Real.log S, (Real.exp_log hSpos).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = Real.exp n := ⟨Real.log N, (Real.exp_log hNpos).symm⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = Real.exp e := ⟨Real.log E, (Real.exp_log hEpos).symm⟩
  simp only [← Real.exp_add, ← Real.exp_sub, ← Real.exp_mul, ← Real.exp_nat_mul,
    Real.exp_le_exp, Real.exp_lt_exp, Real.exp_eq_exp, Real.one_le_exp_iff, Nat.cast_ofNat]
    at hT hS hN hEN hEP hEQ hET ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (ring_nf; done)
    | linarith
    | (intro h; linarith)
    | (intro ω hω; nlinarith [mul_nonneg hω (by linarith : (0 : ℝ) ≤ e - (3 / 4 * t + 3 / 4 * s))])

end PBProof

end TimeSpaceMA

open TimeSpaceMA in
theorem solution (T N S : ℝ) (hT : 1 ≤ T) (hS : 1 ≤ S) (hN : S ^ 2 ≤ N)
    (hE : timeSpaceE T N S < T) :
    let E := timeSpaceE T N S
    let H := N ^ (1 / 2 : ℝ)
    let K := E / S
    let B := T * S / E
    let A := T / E
    let C := E ^ 3 / (T ^ 2 * S ^ 2)
    let D := A * C
    K * S = E ∧ D * B * S = E ∧ A * C * B * S = E ∧ K ^ 2 / (A * D) = E ∧ B * H * K / C ≤ E ∧
      A * B * H ≤ E ∧ N ≤ E ∧
      (T ^ (3 / 4 : ℝ) * N ^ (1 / 8 : ℝ) * S ^ (1 / 2 : ℝ)) ^ (4 / 5 : ℝ) *
          (T ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) * S ^ (1 / 6 : ℝ)) ^ (1 / 5 : ℝ) =
        T ^ (2 / 3 : ℝ) * N ^ (7 / 30 : ℝ) * S ^ (13 / 30 : ℝ) ∧
      T ^ (2 / 3 : ℝ) * N ^ (7 / 30 : ℝ) * S ^ (13 / 30 : ℝ) ≤ E ∧
      1 ≤ A ∧ C * B * S ≤ E ∧ B * H ≤ E ∧
      (A * B ≤ H → N * (A * B) ^ (1 / 4 : ℝ) ≤ E) ∧
      (H ≤ A * B → A * B * N ^ (5 / 8 : ℝ) ≤ E) ∧
      B ≤ T ^ (1 / 4 : ℝ) * S ^ (1 / 2 : ℝ) * N ^ (-(1 / 8) : ℝ) ∧
      T ^ (1 / 4 : ℝ) * S ^ (1 / 2 : ℝ) * N ^ (-(1 / 8) : ℝ) ≤ T ^ (1 / 4 : ℝ) * S ^ (1 / 4 : ℝ) ∧
      ∀ ω' : ℝ, 0 ≤ ω' →
        T * H * B ^ ω' ≤ T ^ (1 + ω' / 4) * H * S ^ (ω' / 4) :=
  PBProof.parameter_bounds T N S hT hS hN hE

#print axioms solution
