-- Prove2me | solution 1 for HotellingEq.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:39.087644+00:00
-- url     : https://prove2.me/submissions/46cbe07a-e003-468d-8408-a19b6570bd5d

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

open HotellingEq MeasureTheory

theorem solution (I : IntInstance) (m i : ℕ) (hi : i ≤ m) (z : ℝ) (hz : z ∈ chiSet I.R m i)
    (p : ℕ) (hp : p ∈ I.Pv) :
    fr z (p : ℝ) ∉ Set.Icc (0 : ℝ) I.R ∨ fr z (p : ℝ) ∈ chiSet I.R m i := by
  by_cases hr : fr z (p : ℝ) ∈ Set.Icc 0 (I.R : ℝ)
  · right
    refine ⟨?_, hr⟩
    obtain ⟨⟨x, hx, k, hk, he⟩, _⟩ := hz
    have hpow : 2 * m ≤ 2 ^ m := by
      clear * - m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        cases n with
        | zero => decide
        | succ n => omega
    have hd : (k : ℝ) / 2 ^ m ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (show k ≤ 2 ^ m by omega)
    have hn : 0 ≤ (k : ℝ) / 2 ^ m := by positivity
    unfold fr at hr ⊢
    rcases hr with ⟨hl, hu⟩
    by_cases h : x ≤ 2 * p
    · by_cases g : 2 * p - x ≤ I.R
      · refine ⟨2 * p - x, g, k, hk, ?_⟩
        rw [Nat.cast_sub h]
        push_cast
        rcases he with e | e
        · right; linarith
        · left; linarith
      · have hgt : (I.R : ℝ) + 1 ≤ 2 * p - (x : ℝ) := by
          rw [le_sub_iff_add_le]; exact_mod_cast (show I.R + 1 + x ≤ 2 * p by omega)
        refine ⟨I.R, le_rfl, 0, Nat.zero_le _, Or.inl ?_⟩
        simp only [Nat.cast_zero, zero_div, add_zero]
        rcases he with e | e <;> linarith
    · have hgt : 2 * (p : ℝ) + 1 ≤ x := by exact_mod_cast (show 2*p+1 ≤ x by omega)
      refine ⟨0, Nat.zero_le _, 0, Nat.zero_le _, Or.inl ?_⟩
      simp only [Nat.cast_zero, zero_div, add_zero]
      rcases he with e | e <;> linarith
  · exact Or.inl hr
