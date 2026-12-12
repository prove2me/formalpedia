-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Fan.ratForm_pos_of_int_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:29:55.152647+00:00
-- url     : https://prove2.me/submissions/c37cee15-87f3-4a12-9ff5-4055af09ffd6

import Mathlib
theorem solution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ)
    (hQ : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < ∑ i, ∑ j, Q i j * v i * v j)
    (w : Fin n → ℚ) (hw : w ≠ 0) : 0 < ∑ i, ∑ j, Q i j * w i * w j := by
  classical
  -- clear denominators
  set D : ℕ := ∏ i, (w i).den with hD
  have hDpos : (0 : ℚ) < D := by
    have : 0 < D := Finset.prod_pos (fun i _ => (w i).den_pos)
    exact_mod_cast this
  have hint : ∀ i, ∃ z : ℤ, (D : ℚ) * w i = z := by
    intro i
    refine ⟨(w i).num * ((D / (w i).den : ℕ) : ℤ), ?_⟩
    have hdvd : (w i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    have hk' : (D : ℚ) = (w i).den * k := by exact_mod_cast hk
    have : D / (w i).den = k := by
      rw [hk]; exact Nat.mul_div_cancel_left _ (w i).den_pos
    rw [this, hk']
    have h2 : w i * (w i).den = (w i).num := Rat.mul_den_eq_num (w i)
    push_cast
    rw [← h2]; ring
  choose v hv using hint
  have hvne : v ≠ 0 := by
    intro h0
    apply hw
    funext i
    have := hv i
    rw [h0] at this
    simp at this
    rcases this with h | h
    · exact absurd h (by exact_mod_cast hDpos.ne')
    · exact h
  have h := hQ v hvne
  have e : ∑ i, ∑ j, Q i j * (v i : ℚ) * (v j : ℚ) = (D : ℚ)^2 * ∑ i, ∑ j, Q i j * w i * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hv i, ← hv j]; ring
  have h' : (0:ℚ) < ∑ i, ∑ j, Q i j * (v i : ℚ) * (v j : ℚ) := by exact_mod_cast h
  rw [e] at h'
  exact pos_of_mul_pos_right h' (by positivity) |> fun x => x
