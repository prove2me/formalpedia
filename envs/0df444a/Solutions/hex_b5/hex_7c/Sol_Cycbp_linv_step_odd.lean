-- Prove2me | solution 1 for Cycbp.linv_step_odd
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:33:36.761384+00:00
-- url     : https://prove2.me/submissions/b5c99211-bac1-45f5-a5bb-4f40a93885ad

import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Theorems.hex_f3.hex_ed.Thm_Cycbp_inSig_of_even_gt

namespace Cycbp

theorem InSig.zero (k : ℕ) : InSig k 0 := ⟨0, 0, by simp⟩

theorem InSig.add {k : ℕ} {X Y : ℤ} (hX : InSig k X) (hY : InSig k Y) : InSig k (X + Y) := by
  obtain ⟨a, b, rfl⟩ := hX
  obtain ⟨c, d, rfl⟩ := hY
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem InSig.nonneg {k : ℕ} (hk : 2 ≤ k) {X : ℤ} (hX : InSig k X) : 0 ≤ X := by
  obtain ⟨a, b, rfl⟩ := hX
  have : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
  positivity

end Cycbp

namespace Cycbp

namespace StepOdd

theorem W_symm {B : ℤ} {x y : ℕ} (h : W B x y) : W B y x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have := h1 (by omega); exact ⟨this.2, this.1⟩
  · have := h2 (by omega); exact ⟨this.2, this.1⟩

theorem run (B : ℤ) (j : ℕ → ℕ) : ∀ m : ℕ,
    (∀ t, t < m → W B (j t) (j (t + 1)) ∧ (j t + j (t + 1)) % 2 = 1) →
    (j 0 : ℤ) ≤ j m + (m : ℤ) * B ∧ (j 0 + j m + m) % 2 = 0
  | 0, _ => by simp; omega
  | m + 1, h => by
    obtain ⟨ih1, ih2⟩ := run B j m (fun t ht => h t (by omega))
    obtain ⟨hw, hp⟩ := h m (by omega)
    have := (hw.1 hp).1
    push_cast
    constructor
    · linarith
    · omega

theorem first_bound (B : ℤ) (j : ℕ → ℕ) (n : ℕ) (hn : n % 2 = 1)
    (hW : ∀ t, t < n → W B (j t) (j (t + 1))) (ho : (j 0 + j n) % 2 = 1)
    (hex : ∃ t, t < n ∧ (j t + j (t + 1)) % 2 = 0) :
    (j 0 : ℤ) + 1 ≤ ((n : ℤ) - 1) * B := by
  classical
  obtain ⟨e, he, hmin⟩ : ∃ e, (e < n ∧ (j e + j (e + 1)) % 2 = 0) ∧
      ∀ t, t < e → (j t + j (t + 1)) % 2 = 1 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht => ?_⟩
    have h1 := Nat.find_min hex ht
    have h2 := (Nat.find_spec hex).1
    have htn : t < n := by omega
    by_contra hc
    exact h1 ⟨htn, by omega⟩
  obtain ⟨r1, r2⟩ := run B j e (fun t ht => ⟨hW t (by omega), hmin t ht⟩)
  have hb := ((hW e he.1).2 he.2).1
  have hen : e + 1 < n := by
    by_contra hc
    have hne : e + 1 = n := by omega
    subst hne
    omega
  have hB0 : (0 : ℤ) ≤ B := by omega
  have h3 : ((e : ℤ) + 1) * B ≤ ((n : ℤ) - 1) * B :=
    mul_le_mul_of_nonneg_right (by omega) hB0
  linarith

end StepOdd

end Cycbp

open Cycbp

open StepOdd in
theorem solution {k i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hi : 2 ≤ i) (j : ℕ → ℕ)
    (hj : ∀ t, t + 1 < k → LInv k i (j t) (j (t + 1))) (ho : ¬ Even (j 0 + j (k - 1))) :
    LInv k (i + 1) (j 0) (j (k - 1)) := by
  have hk1 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by omega
  have hBpow : ((k : ℤ) - 1) ^ (i - 1) * ((k : ℤ) - 1) = ((k : ℤ) - 1) ^ i := by
    rw [← pow_succ, show i - 1 + 1 = i by omega]
  -- per-step weak property
  have hstepW : ∀ x y : ℕ, LInv k i x y → W (((k : ℤ) - 1) ^ i) x y := by
    intro x y h
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨s1, s2⟩ := h1 (by rw [Nat.even_iff]; omega)
      have := s1.nonneg (by omega)
      have := s2.nonneg (by omega)
      constructor <;> linarith
    · obtain ⟨lam, mu, bet, del, alp, gam, ha, hg, hl, hx, hy⟩ := h2 (Nat.even_iff.mpr hp)
      have hl' : ((lam + mu + 1 : ℕ) : ℤ) ≤ (((k - 1) ^ (i - 1) : ℕ) : ℤ) := by exact_mod_cast hl
      push_cast at hl'
      rw [hk1] at hl'
      have hb0 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
      have hk2 : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
      have hmu0 : (0 : ℤ) ≤ (mu : ℤ) := by positivity
      have hlam0 : (0 : ℤ) ≤ (lam : ℤ) := by positivity
      have e1 : (lam : ℤ) * ((k : ℤ) - 1) ≤ (((k : ℤ) - 1) ^ (i - 1) - 1) * ((k : ℤ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hb0
      have e2 : (mu : ℤ) * ((k : ℤ) - 1) ≤ (((k : ℤ) - 1) ^ (i - 1) - 1) * ((k : ℤ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hb0
      have f1 : (0 : ℤ) ≤ (alp + 1) * ((k : ℤ) - 2) := mul_nonneg (by linarith) hk2
      have f2 : (0 : ℤ) ≤ (gam + 1) * ((k : ℤ) - 2) := mul_nonneg (by linarith) hk2
      have f3 : (0 : ℤ) ≤ (bet : ℤ) * k := by positivity
      have f4 : (0 : ℤ) ≤ (del : ℤ) * k := by positivity
      constructor <;> linarith
  have hW : ∀ t, t < k - 1 → W (((k : ℤ) - 1) ^ i) (j t) (j (t + 1)) :=
    fun t ht => hstepW _ _ (hj t (by omega))
  have ho' : (j 0 + j (k - 1)) % 2 = 1 := by rw [Nat.even_iff] at ho; omega
  have hn : (k - 1) % 2 = 1 := by obtain ⟨r, hr⟩ := heven; omega
  have hPow : ((k : ℤ) - 1) ^ (i + 1) = ((k : ℤ) - 1) ^ i * ((k : ℤ) - 1) := pow_succ _ _
  refine ⟨fun _ => ?_, fun he => absurd he ho⟩
  by_cases hall : ∀ t, t < k - 1 → (j t + j (t + 1)) % 2 = 1
  · -- no even step: sum the odd conditions
    have key : ∀ m : ℕ, m ≤ k - 1 →
        InSig k ((m : ℤ) * ((k : ℤ) - 1) ^ i - ((j 0 : ℤ) - j m)) ∧
        InSig k ((m : ℤ) * ((k : ℤ) - 1) ^ i + ((j 0 : ℤ) - j m)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 := InSig.zero k
        constructor <;> convert h0 using 1 <;> simp
      | succ m ih =>
        intro hm
        obtain ⟨a1, a2⟩ := ih (by omega)
        obtain ⟨s1, s2⟩ := (hj m (by omega)).1
          (by rw [Nat.even_iff]; have := hall m (by omega); omega)
        constructor
        · have := a1.add s1
          convert this using 1; push_cast; ring
        · have := a2.add s2
          convert this using 1; push_cast; ring
    obtain ⟨c1, c2⟩ := key (k - 1) le_rfl
    rw [hk1] at c1 c2
    constructor
    · convert c1 using 1; rw [hPow]; ring
    · convert c2 using 1; rw [hPow]; ring
  · -- some even step: both ends are small, conclude by Frobenius
    push Not at hall
    obtain ⟨t0, ht0, hp0⟩ := hall
    have hp0' : (j t0 + j (t0 + 1)) % 2 = 0 := by omega
    have b1 := first_bound _ j (k - 1) hn hW ho' ⟨t0, ht0, hp0'⟩
    have hW' : ∀ t, t < k - 1 →
        W (((k : ℤ) - 1) ^ i) (j (k - 1 - t)) (j (k - 1 - (t + 1))) := by
      intro t ht
      have := W_symm (hW (k - 2 - t) (by omega))
      rw [show k - 1 - t = k - 2 - t + 1 by omega, show k - 1 - (t + 1) = k - 2 - t by omega]
      exact this
    have ho2 : (j (k - 1 - 0) + j (k - 1 - (k - 1))) % 2 = 1 := by
      rw [Nat.sub_zero, Nat.sub_self]; omega
    have hex2 : ∃ t, t < k - 1 ∧ (j (k - 1 - t) + j (k - 1 - (t + 1))) % 2 = 0 :=
      ⟨k - 2 - t0, by omega, by
        rw [show k - 1 - (k - 2 - t0) = t0 + 1 by omega,
          show k - 1 - (k - 2 - t0 + 1) = t0 by omega]
        omega⟩
    have b2 := first_bound _ (fun t => j (k - 1 - t)) (k - 1) hn hW' ho2 hex2
    simp only [Nat.sub_zero] at b2
    rw [hk1] at b1 b2
    have hBge : ((k : ℤ) - 1) ^ 2 ≤ ((k : ℤ) - 1) ^ i :=
      pow_le_pow_right₀ (by omega) hi
    have hodd : Odd (((k : ℤ) - 1) ^ (i + 1)) := by
      apply Odd.pow
      obtain ⟨r, hr⟩ := heven
      exact ⟨(r : ℤ) - 1, by rw [hr]; push_cast; ring⟩
    have hsq : (0 : ℤ) ≤ (k : ℤ) ^ 2 := sq_nonneg _
    have hj0 : (0 : ℤ) ≤ (j 0 : ℤ) := by positivity
    have hjk : (0 : ℤ) ≤ (j (k - 1) : ℤ) := by positivity
    have hlow1 : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 <
        2 * (((k : ℤ) - 1) ^ (i + 1) - ((j 0 : ℤ) - j (k - 1))) := by
      rw [hPow]; nlinarith
    have hlow2 : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 <
        2 * (((k : ℤ) - 1) ^ (i + 1) + ((j 0 : ℤ) - j (k - 1))) := by
      rw [hPow]; nlinarith
    obtain ⟨u, hu⟩ := hodd
    generalize ((k : ℤ) - 1) ^ (i + 1) = P at hu hlow1 hlow2 ⊢
    subst hu
    constructor
    · refine inSig_of_even_gt hk heven ⟨u - (((j 0 + j (k - 1)) / 2 : ℕ) : ℤ) + j (k - 1), ?_⟩ hlow1
      omega
    · refine inSig_of_even_gt hk heven ⟨u + (((j 0 + j (k - 1)) / 2 : ℕ) : ℤ) - j (k - 1) + 1, ?_⟩
        hlow2
      omega
