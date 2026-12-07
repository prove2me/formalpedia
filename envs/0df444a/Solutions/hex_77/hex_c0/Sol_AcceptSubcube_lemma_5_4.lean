-- Prove2me | solution 1 for AcceptSubcube.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:36:27.584762+00:00
-- url     : https://prove2.me/submissions/0cb08727-daa7-4dc5-b962-d5e11ad59309

import Mathlib
import Definitions.hex_89.hex_e0.Def_AcceptSubcube_GInst
import Definitions.hex_4d.hex_e0.Def_AcceptSubcube_cost

namespace AS54

/-- core inequality (1) in real variables -/
theorem core (ℓ j : ℕ) (hℓ : 0 < ℓ) (hj : j ≤ ℓ) (c r P B D : ℝ) (hc : 0 < c) (hr : 0 ≤ r)
    (hP : 0 < P) (hB : 0 < B) (hD : 0 ≤ D) (h : r ^ ℓ ≤ c * B / P) :
    D * r ^ j / B ≤ c ^ ((j : ℝ) / (ℓ : ℝ)) * (D / P) *
      (B / P) ^ (-(((ℓ - j : ℕ) : ℝ) / (ℓ : ℝ))) := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set u := B / P with hu
  have hu0 : 0 < u := div_pos hB hP
  have h' : r ^ ℓ ≤ c * u := by rw [hu, ← mul_div_assoc]; exact h
  have hx0 : (0 : ℝ) ≤ (j : ℝ) / ℓ := by positivity
  have hrj : r ^ j = (r ^ ℓ) ^ ((j : ℝ) / ℓ) := by
    rw [← Real.rpow_natCast r ℓ, ← Real.rpow_mul hr, ← Real.rpow_natCast r j]
    congr 1
    field_simp
  have h1 : r ^ j ≤ c ^ ((j : ℝ) / ℓ) * u ^ ((j : ℝ) / ℓ) := by
    rw [hrj, ← Real.mul_rpow hc.le hu0.le]
    exact Real.rpow_le_rpow (pow_nonneg hr ℓ) h' hx0
  have hexp : u ^ (-(((ℓ - j : ℕ) : ℝ) / (ℓ : ℝ))) = u ^ ((j : ℝ) / ℓ) / u := by
    rw [Nat.cast_sub hj, ← Real.rpow_sub_one hu0.ne']
    congr 1
    field_simp
    ring
  have hBu : B = P * u := by rw [hu]; field_simp
  rw [hexp]
  have h2 : D * r ^ j / B ≤ D * (c ^ ((j : ℝ) / ℓ) * u ^ ((j : ℝ) / ℓ)) / B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hD) hB.le
  refine h2.trans (le_of_eq ?_)
  rw [hBu]
  field_simp

theorem choose_add_le (n a b : ℕ) : n.choose (a + b) ≤ n.choose a * n ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : n.choose (a + b + 1) * (a + b + 1) = n.choose (a + b) * (n - (a + b)) :=
      Nat.choose_succ_right_eq n (a + b)
    have h2 : n.choose (a + b + 1) ≤ n.choose (a + b) * n := by
      calc n.choose (a + b + 1) ≤ n.choose (a + b + 1) * (a + b + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = n.choose (a + b) * (n - (a + b)) := h1
        _ ≤ n.choose (a + b) * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc n.choose (a + (b + 1)) = n.choose (a + b + 1) := by rw [add_assoc]
      _ ≤ n.choose (a + b) * n := h2
      _ ≤ n.choose a * n ^ b * n := Nat.mul_le_mul_right _ ih
      _ = n.choose a * n ^ (b + 1) := by rw [pow_succ, mul_assoc]

theorem rpow_le_max (c x : ℝ) (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : c ^ x ≤ max 1 c := by
  rcases le_total c 1 with h | h
  · exact (Real.rpow_le_one hc.le h hx0).trans (le_max_left _ _)
  · calc c ^ x ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hx1
      _ = c := Real.rpow_one c
      _ ≤ max 1 c := le_max_right _ _

end AS54

open AcceptSubcube AS54 in
theorem solution (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) :
    (∀ t : ℕ, t ≤ k - 2 → ∀ n : ℕ, k ≤ n → ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ B : ℝ,
        (n.choose t : ℝ) < B → (r : ℝ) ^ (k - t) ≤ c * B / (n.choose t : ℝ) →
        (∀ j : ℕ, j ≤ k - t →
          (Dj k j n : ℝ) * (r : ℝ) ^ j / B ≤
            c ^ ((j : ℝ) / ((k - t : ℕ) : ℝ)) * ((Dj k j n : ℝ) / (n.choose t : ℝ)) *
              (B / (n.choose t : ℝ)) ^ (-(((k - t - j : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)))) ∧
        (Dj k (k - t) n : ℝ) * (r : ℝ) ^ (k - t) ≤ c * B) ∧
    (∃ C : ℝ, ∀ t : ℕ, t ≤ k - 2 → 4 ≤ k - t → ∀ n : ℕ, k ≤ n → ∀ r : ℕ, 1 ≤ r → r ≤ n →
        ∀ B : ℝ, (n.choose t : ℝ) < B → (r : ℝ) ^ (k - t) ≤ c * B / (n.choose t : ℝ) →
        (Dj k 3 n : ℝ) * (r : ℝ) ^ 3 / B ≤
          C * (n : ℝ) ^ (k - t - 3) *
            (B / (n.choose t : ℝ)) ^ (-(((k - t - 3 : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)))) := by
  have hpre : ∀ t : ℕ, t ≤ k - 2 → ∀ n : ℕ, k ≤ n → ∀ B : ℝ, (n.choose t : ℝ) < B →
      (0 : ℝ) < (n.choose t : ℝ) ∧ 0 < B ∧ 0 < k - t := by
    intro t ht n hn B hB
    have h1 : 0 < n.choose t := Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < (n.choose t : ℝ) := by exact_mod_cast h1
    exact ⟨h2, by linarith, by omega⟩
  refine ⟨?_, max 1 c, ?_⟩
  · intro t ht n hn r hr1 hrn B hB hrl
    obtain ⟨hP, hB0, hℓ⟩ := hpre t ht n hn B hB
    refine ⟨fun j hj => core (k - t) j hℓ hj c r _ B _ hc (Nat.cast_nonneg r) hP hB0
      (Nat.cast_nonneg _) hrl, ?_⟩
    have hD : Dj k (k - t) n ≤ n.choose t := by
      unfold Dj
      rw [show k - (k - t) = t by omega]
      exact Nat.choose_le_choose t (Nat.sub_le _ _)
    have hD' : (Dj k (k - t) n : ℝ) ≤ (n.choose t : ℝ) := by exact_mod_cast hD
    have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ (k - t) := by positivity
    calc (Dj k (k - t) n : ℝ) * (r : ℝ) ^ (k - t)
        ≤ (n.choose t : ℝ) * (c * B / (n.choose t : ℝ)) :=
          mul_le_mul hD' hrl hr0 hP.le
      _ = c * B := by field_simp
  · intro t ht h4 n hn r hr1 hrn B hB hrl
    obtain ⟨hP, hB0, hℓ⟩ := hpre t ht n hn B hB
    have h1 := core (k - t) 3 hℓ (by omega) c r _ B (Dj k 3 n : ℝ) hc (Nat.cast_nonneg r) hP hB0
      (Nat.cast_nonneg _) hrl
    have hD : Dj k 3 n ≤ n.choose t * n ^ (k - t - 3) := by
      unfold Dj
      have e : k - 3 = t + (k - t - 3) := by omega
      rw [e]
      exact (Nat.choose_le_choose _ (Nat.sub_le _ _)).trans (choose_add_le n t (k - t - 3))
    have hD' : (Dj k 3 n : ℝ) / (n.choose t : ℝ) ≤ (n : ℝ) ^ (k - t - 3) := by
      rw [div_le_iff₀ hP]
      have : ((Dj k 3 n : ℕ) : ℝ) ≤ ((n.choose t * n ^ (k - t - 3) : ℕ) : ℝ) := by
        exact_mod_cast hD
      push_cast at this
      linarith
    have hℓr : (0 : ℝ) < ((k - t : ℕ) : ℝ) := by exact_mod_cast hℓ
    have hc3 : c ^ (((3 : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)) ≤ max 1 c := by
      refine rpow_le_max c _ hc (by positivity) ?_
      rw [div_le_one hℓr]
      have : (3 : ℕ) ≤ k - t := by omega
      exact_mod_cast this
    have hu : (0 : ℝ) ≤ (B / (n.choose t : ℝ)) ^
        (-(((k - t - 3 : ℕ) : ℝ) / ((k - t : ℕ) : ℝ))) :=
      Real.rpow_nonneg (div_nonneg hB0.le hP.le) _
    have hDn : (0 : ℝ) ≤ (Dj k 3 n : ℝ) / (n.choose t : ℝ) := by positivity
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hu
    exact mul_le_mul hc3 hD' hDn (le_trans zero_le_one (le_max_left _ _))
