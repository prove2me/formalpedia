-- Prove2me | solution 1 for ChoresWMMS.tie_break_halving
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:41:50.35295+00:00
-- url     : https://prove2.me/submissions/4c242581-0e87-4c26-8230-013d3ebce81a

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

open ChoresWMMS Finset

theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (e : Fin m) (a b : Fin n) (ha : own e = some a) (hb : b ∈ activeSet I own e)
    (hw : I.w b < I.w a) :
    I.v a e < I.v b e ∧ 2 * I.v a e ≤ I.v b e := by
  have hlt : I.v a e < I.v b e := by
    rcases hrun e with ⟨_, hn⟩ | ⟨a', _, ha', hmin, htie⟩
    · rw [ha] at hn; exact absurd hn (by simp)
    · rw [ha] at ha'
      obtain rfl : a = a' := Option.some.inj ha'
      rcases (hmin b hb).lt_or_eq with h | h
      · exact h
      · exact absurd (htie b hb h.symm) (not_le.mpr hw)
  refine ⟨hlt, ?_⟩
  obtain ⟨hV, _, _, _, _, hdy, _, _⟩ := hI
  have hW : 0 < I.w 0 := hV.1 0
  obtain ⟨p, hp⟩ := hdy a e
  obtain ⟨q, hq⟩ := hdy b e
  rw [hp, hq] at hlt ⊢
  have hqp : q < p := by
    by_contra hcon
    rw [not_lt] at hcon
    have : (2 : ℝ) ^ p ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hcon
    have : I.w 0 / 2 ^ q ≤ I.w 0 / 2 ^ p := div_le_div_of_nonneg_left hW.le (by positivity) this
    linarith
  obtain ⟨r, rfl⟩ : ∃ r, p = q + 1 + r := ⟨p - q - 1, by omega⟩
  rw [pow_add, pow_succ]
  have h1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h2]
  nlinarith [mul_pos hW h2]
