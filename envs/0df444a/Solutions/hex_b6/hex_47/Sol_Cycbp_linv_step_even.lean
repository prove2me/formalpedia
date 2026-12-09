-- Prove2me | solution 1 for Cycbp.linv_step_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:32:18.263347+00:00
-- url     : https://prove2.me/submissions/a8a4c4d8-2dc0-4616-ad31-46d6df4d8866

import Definitions.hex_79.hex_cc.Def_FMS1_Even_Lower_Inv
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem InSig.zero (k : ℕ) : InSig k 0 := ⟨0, 0, by simp⟩

theorem InSig.add {k : ℕ} {X Y : ℤ} (hX : InSig k X) (hY : InSig k Y) : InSig k (X + Y) := by
  obtain ⟨a, b, rfl⟩ := hX
  obtain ⟨c, d, rfl⟩ := hY
  exact ⟨a + c, b + d, by push_cast; ring⟩

end Cycbp

namespace Cycbp

/-- Telescoping along a run of steps each of the form `f t - f (t+1) = B - s`, `s ∈ Σ`. -/
theorem linv_step_even_tele {k : ℕ} (B : ℤ) (f : ℕ → ℤ) (m : ℕ) : ∀ d : ℕ,
    (∀ t, m ≤ t → t < m + d → InSig k (B - (f t - f (t + 1)))) →
    ∃ S, InSig k S ∧ f m = f (m + d) + (d : ℤ) * B - S
  | 0, _ => ⟨0, InSig.zero k, by simp⟩
  | d + 1, h => by
    obtain ⟨S, hS, hf⟩ := linv_step_even_tele B f m d (fun t h1 h2 => h t h1 (by omega))
    have hs := h (m + d) (by omega) (by omega)
    refine ⟨S + (B - (f (m + d) - f (m + d + 1))), hS.add hs, ?_⟩
    rw [← Nat.add_assoc]
    push_cast
    linear_combination hf

end Cycbp

open Cycbp

theorem solution {k i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hi : 1 ≤ i) (j : ℕ → ℕ)
    (hj : ∀ t, t + 1 < k → LInv k i (j t) (j (t + 1))) (he : Even (j 0 + j (k - 1))) :
    LInv k (i + 1) (j 0) (j (k - 1)) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  -- there is an even step
  have hex : ∃ t, t + 1 < k ∧ Even (j t + j (t + 1)) := by
    by_contra hno
    push Not at hno
    have key : ∀ t, t ≤ k - 1 → (Even (j 0 + j t) ↔ Even t) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := hno t (by omega)
        have h2 := ih (by omega)
        rw [Nat.even_add] at h1 h2 ⊢
        rw [Nat.even_add_one]
        tauto
    have hk1 : ¬ Even (k - 1) := by
      intro h
      obtain ⟨r, hr⟩ := heven
      obtain ⟨s, hs⟩ := h
      omega
    exact hk1 ((key (k - 1) le_rfl).mp he)
  -- first even step
  obtain ⟨e1, he1, hlt1⟩ : ∃ e, (e + 1 < k ∧ Even (j e + j (e + 1))) ∧
      ∀ t, t < e → ¬ Even (j t + j (t + 1)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht h =>
      Nat.find_min hex ht ⟨by have := Nat.find_spec hex; omega, h⟩⟩
  -- last even step
  obtain ⟨e2, he2, hgt2, hle⟩ : ∃ e, (e + 1 < k ∧ Even (j e + j (e + 1))) ∧
      (∀ t, e < t → t + 1 < k → ¬ Even (j t + j (t + 1))) ∧ e1 ≤ e := by
    refine ⟨Nat.findGreatest (fun t => Even (j t + j (t + 1))) (k - 2), ⟨?_, ?_⟩, ?_, ?_⟩
    · have := Nat.findGreatest_le (P := fun t => Even (j t + j (t + 1))) (k - 2)
      omega
    · exact Nat.findGreatest_spec (P := fun t => Even (j t + j (t + 1))) (m := e1)
        (by omega) he1.2
    · intro t ht1 ht2
      exact Nat.findGreatest_is_greatest (P := fun t => Even (j t + j (t + 1))) ht1 (by omega)
    · exact Nat.le_findGreatest (P := fun t => Even (j t + j (t + 1))) (by omega) he1.2
  obtain ⟨d2, hd2⟩ : ∃ d, d = k - 2 - e2 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = (k - 1) ^ n := ⟨_, rfl⟩
  have hkc : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by omega
  have hPZ : (P : ℤ) = ((k : ℤ) - 1) ^ n := by rw [hPdef, Nat.cast_pow, hkc]
  have hpow : (k - 1) ^ (n + 1) = (k - 1) * P := by rw [hPdef, pow_succ, mul_comm]
  -- representations of the two inner ends
  have claim : ∃ (lam1 mu2 bet1 del2 : ℕ) (alp1 gam2 : ℤ), -1 ≤ alp1 ∧ -1 ≤ gam2 ∧
      e1 * P + lam1 + (d2 * P + mu2) + 1 ≤ (k - 1) * P ∧
      (j e1 : ℤ) = lam1 * ((k : ℤ) - 1) - alp1 * ((k : ℤ) - 2) - bet1 * k ∧
      (j (e2 + 1) : ℤ) = mu2 * ((k : ℤ) - 1) - gam2 * ((k : ℤ) - 2) - del2 * k := by
    have hc : e1 * P + d2 * P = (e1 + d2) * P := (add_mul _ _ _).symm
    rcases eq_or_lt_of_le hle with h | h
    · subst h
      obtain ⟨lam1, mu1, bet1, del1, alp1, gam1, ha1, hg1, hb1, hx1, hy1⟩ :=
        (hj e1 he1.1).2 he1.2
      simp only [Nat.add_sub_cancel] at hb1
      rw [← hPdef] at hb1
      refine ⟨lam1, mu1, bet1, del1, alp1, gam1, ha1, hg1, ?_, hx1, hy1⟩
      rw [show e1 + d2 = k - 2 by omega] at hc
      have : (k - 1) * P = (k - 2) * P + P := by
        rw [show k - 1 = (k - 2) + 1 by omega, add_mul, one_mul]
      omega
    · obtain ⟨lam1, mu1, bet1, del1, alp1, gam1, ha1, hg1, hb1, hx1, hy1⟩ :=
        (hj e1 he1.1).2 he1.2
      obtain ⟨lam2, mu2, bet2, del2, alp2, gam2, ha2, hg2, hb2, hx2, hy2⟩ :=
        (hj e2 he2.1).2 he2.2
      simp only [Nat.add_sub_cancel] at hb1 hb2
      rw [← hPdef] at hb1 hb2
      refine ⟨lam1, mu2, bet1, del2, alp1, gam2, ha1, hg2, ?_, hx1, hy2⟩
      have h3 : (e1 + d2) * P ≤ (k - 3) * P := Nat.mul_le_mul_right _ (by omega)
      have : (k - 1) * P = (k - 3) * P + 2 * P := by
        rw [show k - 1 = (k - 3) + 2 by omega, add_mul]
      omega
  obtain ⟨lam1, mu2, bet1, del2, alp1, gam2, ha1, hg2, hb, hx1, hy2⟩ := claim

  -- telescoping before e1
  obtain ⟨S1, hS1, h0⟩ := linv_step_even_tele (k := k) (((k : ℤ) - 1) ^ (n + 1)) (fun t => (j t : ℤ)) 0 e1
    (fun t _ ht => ((hj t (by omega)).1 (hlt1 t (by omega))).1)
  simp only [zero_add] at h0
  -- telescoping after e2
  obtain ⟨S2, hS2, h1⟩ := linv_step_even_tele (k := k) (((k : ℤ) - 1) ^ (n + 1)) (fun t => -(j t : ℤ)) (e2 + 1) d2
    (fun t ht1 ht2 => by
      have := ((hj t (by omega)).1 (hgt2 t (by omega) (by omega))).2
      convert this using 2
      ring)
  rw [show e2 + 1 + d2 = k - 1 by omega] at h1

  obtain ⟨x1, y1, hS1e⟩ := hS1
  obtain ⟨x2, y2, hS2e⟩ := hS2
  refine ⟨fun h => absurd he h, fun _ => ?_⟩
  refine ⟨e1 * P + lam1, d2 * P + mu2, bet1 + y1, del2 + y2, alp1 + x1, gam2 + x2,
    by omega, by omega, ?_, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    rw [hpow]
    exact hb
  · push_cast
    rw [hPZ]
    rw [hS1e] at h0
    linear_combination h0 + hx1
  · push_cast
    rw [hPZ]
    rw [hS2e] at h1
    linear_combination h1 + hy2
