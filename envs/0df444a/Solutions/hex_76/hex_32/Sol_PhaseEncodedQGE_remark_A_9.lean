-- Prove2me | solution 1 for PhaseEncodedQGE.remark_A_9
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T09:08:19.272923+00:00
-- url     : https://prove2.me/submissions/7a82cf98-c8a1-46ef-b4a1-326f810967aa

import Mathlib
import Definitions.hex_e4.hex_21.Def_PhaseEncodedQGE_Profile

set_option autoImplicit false
open PhaseEncodedQGE Complex Finset

lemma sum10 (x : ℝ) : (∑ m ∈ range 10, ((x:ℂ) * I) ^ m / (m.factorial : ℂ)) =
    ((1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 : ℝ) : ℂ) +
    ((x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 : ℝ) : ℂ) * I := by
  have h2 : I ^ 2 = -1 := I_sq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, Nat.factorial]
  push_cast
  have h3 : I^3 = -I := by rw [pow_succ, h2]; ring
  have h4 : I^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, h2]; ring
  have h5 : I^5 = I := by rw [pow_succ, h4]; ring
  have h6 : I^6 = -1 := by rw [show 6 = 2*3 from rfl, pow_mul, h2]; norm_num
  have h7 : I^7 = -I := by rw [pow_succ, h6]; ring
  have h8 : I^8 = 1 := by rw [show 8 = 2*4 from rfl, pow_mul, h2]; norm_num
  have h9 : I^9 = I := by rw [pow_succ, h8]; ring
  simp only [h3, h2, pow_zero, pow_one]
  ring

lemma cos_tay (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320)| ≤ |x| ^ 10 * (11 / 36288000) := by
  have hb := Complex.exp_bound (x := (x:ℂ) * I) (by simpa using hx) (n := 10) (by norm_num)
  rw [sum10] at hb
  have hre := Complex.abs_re_le_norm (exp ((x:ℂ) * I) - (((1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 : ℝ) : ℂ) +
    ((x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 : ℝ) : ℂ) * I))
  simp only [Complex.sub_re, Complex.add_re, exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre
  have hn : ‖(x:ℂ) * I‖ = |x| := by simp
  rw [hn] at hb
  norm_num [Nat.factorial] at hb hre ⊢
  linarith

lemma cos_iv (x a b : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1) :
    (1 - b^2/2 + b^4/24 - b^6/720 + b^8/40320) - b^10 * (11/36288000) ≤ Real.cos x ∧
    Real.cos x ≤ (1 - a^2/2 + a^4/24 - a^6/720 + a^8/40320) + a^10 * (11/36288000) := by
  have hpi := Real.pi_gt_three
  have h1 : Real.cos b ≤ Real.cos x := Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans hax) (by linarith) hxb
  have h2 : Real.cos x ≤ Real.cos a := Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) hax
  have ta := abs_le.mp (cos_tay a (by rw [abs_of_nonneg ha]; linarith))
  have tb := abs_le.mp (cos_tay b (by rw [abs_of_nonneg (by linarith)]; linarith))
  rw [abs_of_nonneg ha] at ta
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ b)] at tb
  constructor <;> linarith [ta.1, ta.2, tb.1, tb.2]

lemma cneg (z w : ℝ) (h : z = -w) : Real.cos z = Real.cos w := by rw [h, Real.cos_neg]

lemma hX1 : hX 1 2 0 = Real.cos 6 ∧ hX 1 2 1 = Real.cos 2 := by
  constructor <;> norm_num [hX]

lemma hX2 : hX 2 2 0 = Real.cos 6 + Real.cos 12 ∧ hX 2 2 1 = Real.cos 2 + Real.cos 4 := by
  have : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by rfl
  constructor <;> norm_num [hX, this]

lemma hXg (γ : ℝ) : hX 1 γ 0 = Real.cos (3 * γ) ∧ hX 1 γ 1 = Real.cos γ := by
  constructor <;> simp [hX] <;> (try rw [Real.cos_neg]) <;> ring_nf <;> (try rw [Real.cos_neg])

lemma one_defect {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (v : Fin n) :
    Ein G {v} = 1 ∧ Eout G {v} = n - 4 := by
  classical
  have hk : ∀ j, kdef G {v} j = if G.Adj j v then 1 else 0 := by
    intro j
    unfold kdef
    rw [Finset.inter_singleton]
    by_cases h : G.Adj j v
    · rw [if_pos (by simp [nbrs, h]), if_pos h]; simp
    · rw [if_neg (by simp [nbrs, h]), if_neg h]; simp
  have hvv : ¬ G.Adj v v := G.irrefl
  constructor
  · unfold Ein qin
    simp only [hk]
    rw [Finset.filter_singleton, Finset.filter_singleton]
    simp [hvv]
  · unfold Eout qout
    simp only [hk]
    have h3 : (Finset.filter (fun j => (if G.Adj j v then 1 else 0) = 3) (Finset.univ \ {v})) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _; split_ifs <;> norm_num
    rw [h3, Finset.card_empty, add_zero]
    have h0 : (Finset.filter (fun j => (if G.Adj j v then 1 else 0) = 0) (Finset.univ \ {v})) =
        Finset.univ \ insert v (nbrs G v) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
        Finset.mem_insert, nbrs, true_and]
      by_cases h : G.Adj j v
      · simp [h, G.adj_comm v j]
      · simp [h, G.adj_comm v j]
    rw [h0, Finset.card_univ_sdiff, Finset.card_insert_of_notMem (by simp [nbrs, hvv]),
      Fintype.card_fin]
    have := hG v
    unfold degree at this
    rw [this]

lemma sq_trick (q a b : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a^2 < q^2) (h2 : q^2 < b^2) :
    a < q ∧ q < b := by
  constructor
  · by_contra h; push Not at h
    have := pow_le_pow_left₀ hq h 2; linarith
  · by_contra h; push Not at h
    have := pow_le_pow_left₀ hb h 2; linarith

lemma cos3_iff (γ : ℝ) : Real.cos (3 * γ) = Real.cos γ ↔ ∃ k : ℤ, γ = Real.pi / 2 * k := by
  rw [Real.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, h | h⟩
    · exact ⟨-2 * k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Or.inr (by rw [hk]; ring)⟩

theorem solution :
    |Real.tan ((23 / 8 : ℝ) / 2) ^ 2 - 55.616| < 5e-4 ∧
    (∀ n m : ℕ, n ≤ 56 → 1 ≤ m → (n : ℝ) - m < Real.tan ((23 / 8 : ℝ) / 2) ^ 2) ∧
    (∀ n m : ℕ, (n : ℝ) - m ≤ 54 →
      min 1 (Real.tan ((23 / 8 : ℝ) / 2) ^ 2 - ((n : ℝ) - m)) = 1) ∧
    hX 1 2 0 - hX 1 2 1 = Real.cos (3 * 2) - Real.cos 2 ∧
    |(Real.cos (3 * 2) - Real.cos 2) - 1.376| < 5e-4 ∧
    hX 2 2 0 - hX 2 2 1 = (Real.cos (3 * 2) + Real.cos (6 * 2)) - (Real.cos 2 + Real.cos (2 * 2)) ∧
    |((Real.cos (3 * 2) + Real.cos (6 * 2)) - (Real.cos 2 + Real.cos (2 * 2))) - 2.874| < 5e-4 ∧
    |(|hX 1 2 0 - hX 1 2 1| / Real.tan ((23 / 8 : ℝ) / 2)) - 0.1846| < 5e-5 ∧
    |(|hX 2 2 0 - hX 2 2 1| / Real.tan ((23 / 8 : ℝ) / 2)) - 0.3854| < 5e-5 ∧
    (∀ γ : ℝ, hX 1 γ 0 ≠ hX 1 γ 1 ↔ ¬ ∃ k : ℤ, γ = Real.pi / 2 * k) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ v : Fin n,
      Ein G {v} = 1 ∧ Eout G {v} = n - 4) := by
  have hpi1 : (3.14159265358 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi2 : Real.pi < 3.14159265359 := by linarith [Real.pi_lt_d20]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.pi / 2 - 23 / 16 := ⟨_, rfl⟩
  have hC := cos_iv y (3.14159265358/2 - 23/16) (3.14159265359/2 - 23/16) (by norm_num)
    (by rw [hy]; linarith) (by rw [hy]; linarith) (by norm_num)
  norm_num at hC
  have hC1 : (0.991129190953:ℝ) ≤ Real.cos y := by linarith [hC.1]
  have hC2 : Real.cos y ≤ 0.991129190955 := by linarith [hC.2]
  have h1 := cos_iv 1 1 1 (by norm_num) le_rfl le_rfl le_rfl
  norm_num at h1
  have hc11 : (0.540302276234:ℝ) ≤ Real.cos 1 := by linarith [h1.1]
  have hc12 : Real.cos 1 ≤ 0.540302882496 := by linarith [h1.2]
  have h6e : Real.cos 6 = Real.cos (2 * Real.pi - 6) := by
    rw [show 2 * Real.pi - 6 = -(6 - 2 * Real.pi) by ring, Real.cos_neg, Real.cos_sub_two_pi]
  have h6 := cos_iv (2 * Real.pi - 6) (2 * 3.14159265358 - 6) (2 * 3.14159265359 - 6) (by norm_num)
    (by linarith) (by linarith) (by norm_num)
  norm_num at h6
  try rw [← h6e] at h6
  have hc61 : (0.96017028665:ℝ) ≤ Real.cos 6 := by linarith [h6.1]
  have hc62 : Real.cos 6 ≤ 0.960170286658 := by linarith [h6.2]
  have h12e : Real.cos 12 = Real.cos (4 * Real.pi - 12) := by
    rw [show 4 * Real.pi - 12 = -(12 - 2 * Real.pi - 2 * Real.pi) by ring, Real.cos_neg,
      Real.cos_sub_two_pi, Real.cos_sub_two_pi]
  have h12 := cos_iv (4 * Real.pi - 12) (4 * 3.14159265358 - 12) (4 * 3.14159265359 - 12)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at h12
  try rw [← h12e] at h12
  have hc121 : (0.843853958636:ℝ) ≤ Real.cos 12 := by linarith [h12.1]
  have hc122 : Real.cos 12 ≤ 0.843853960717 := by linarith [h12.2]
  clear hC h1 h6 h12 h6e h12e
  have hc2e : Real.cos 2 = 2 * Real.cos 1 ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; norm_num
  have hc4e : Real.cos 4 = 2 * Real.cos 2 ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; norm_num
  have s1 := pow_le_pow_left₀ (by norm_num) hc11 2
  have s1' := pow_le_pow_left₀ (by linarith) hc12 2
  have hc21 : (-0.4161469006:ℝ) ≤ Real.cos 2 := by rw [hc2e]; norm_num at s1 s1' ⊢; linarith
  have hc22 : Real.cos 2 ≤ -0.4161455903 := by rw [hc2e]; norm_num at s1 s1' ⊢; linarith
  have s2 := pow_le_pow_left₀ (by norm_num) (show (0.4161455903:ℝ) ≤ -Real.cos 2 by linarith) 2
  have s2' := pow_le_pow_left₀ (by linarith) (show -Real.cos 2 ≤ (0.4161469006:ℝ) by linarith) 2
  rw [neg_sq] at s2 s2'
  have hc41 : (-0.6536456954:ℝ) ≤ Real.cos 4 := by rw [hc4e]; norm_num at s2 s2' ⊢; linarith
  have hc42 : Real.cos 4 ≤ -0.6536435142 := by rw [hc4e]; norm_num at s2 s2' ⊢; linarith
  -- tangent
  have hy0 : 0 < y := by rw [hy]; linarith
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by rw [hy]; linarith)
  have harg : (23 / 8 : ℝ) / 2 = Real.pi / 2 - y := by rw [hy]; ring
  have htan : Real.tan ((23 / 8 : ℝ) / 2) = Real.cos y / Real.sin y := by
    rw [harg, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have htpos : 0 < Real.tan ((23 / 8 : ℝ) / 2) := by rw [htan]; exact div_pos (by linarith) hsy
  have sC := pow_le_pow_left₀ (by norm_num) hC1 2
  have sC' := pow_le_pow_left₀ (by linarith) hC2 2
  have hs2 : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := Real.sin_sq y
  have hT : Real.tan ((23 / 8 : ℝ) / 2) ^ 2 = Real.cos y ^ 2 / Real.sin y ^ 2 := by rw [htan, div_pow]
  have hsp : 0 < Real.sin y ^ 2 := by positivity
  have hT1 : (55.6157:ℝ) ≤ Real.tan ((23 / 8 : ℝ) / 2) ^ 2 := by
    rw [hT, le_div_iff₀ hsp, hs2]; norm_num at sC sC' ⊢; linarith
  have hT2 : Real.tan ((23 / 8 : ℝ) / 2) ^ 2 ≤ 55.6158 := by
    rw [hT, div_le_iff₀ hsp, hs2]; norm_num at sC sC' ⊢; linarith
  generalize Real.tan ((23 / 8 : ℝ) / 2) = tn at htpos hT1 hT2 ⊢
  have e62 : Real.cos (3 * 2) = Real.cos 6 := by norm_num
  have e122 : Real.cos (6 * 2) = Real.cos 12 := by norm_num
  have e42 : Real.cos (2 * 2) = Real.cos 4 := by norm_num
  rw [e62, e122, e42]
  have hd1 := hX1
  have hd2 := hX2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · intro n m hn hm
    have : (n:ℝ) ≤ 56 := by exact_mod_cast hn
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · intro n m h
    rw [min_eq_left]; linarith
  · rw [hd1.1, hd1.2]
  · rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · rw [hd2.1, hd2.2]
  · rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · rw [hd1.1, hd1.2, abs_of_pos (show (0:ℝ) < Real.cos 6 - Real.cos 2 by linarith)]
    have dl := pow_le_pow_left₀ (by norm_num) (show (1.3763158:ℝ) ≤ Real.cos 6 - Real.cos 2 by linarith) 2
    have du := pow_le_pow_left₀ (by linarith) (show Real.cos 6 - Real.cos 2 ≤ (1.3763172:ℝ) by linarith) 2
    have hq : ((Real.cos 6 - Real.cos 2) / tn) ^ 2 = (Real.cos 6 - Real.cos 2) ^ 2 / tn ^ 2 := div_pow _ _ _
    have htp2 : 0 < tn ^ 2 := by positivity
    have q1 : (0.18455:ℝ) ^ 2 < ((Real.cos 6 - Real.cos 2) / tn) ^ 2 := by
      rw [hq, lt_div_iff₀ htp2]; norm_num at dl du ⊢; linarith
    have q2 : ((Real.cos 6 - Real.cos 2) / tn) ^ 2 < (0.18465:ℝ) ^ 2 := by
      rw [hq, div_lt_iff₀ htp2]; norm_num at dl du ⊢; linarith
    have := sq_trick _ _ _ (div_nonneg (by linarith) htpos.le) (by norm_num) (by norm_num) q1 q2
    rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith [this.1, this.2]
  · rw [hd2.1, hd2.2, abs_of_pos (show (0:ℝ) < Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4) by linarith)]
    have dl := pow_le_pow_left₀ (by norm_num) (show (2.8738133:ℝ) ≤ Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4) by linarith) 2
    have du := pow_le_pow_left₀ (by linarith) (show Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4) ≤ (2.8738169:ℝ) by linarith) 2
    have hq : ((Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4)) / tn) ^ 2 =
      (Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4)) ^ 2 / tn ^ 2 := div_pow _ _ _
    have htp2 : 0 < tn ^ 2 := by positivity
    have q1 : (0.38535:ℝ) ^ 2 < ((Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4)) / tn) ^ 2 := by
      rw [hq, lt_div_iff₀ htp2]; norm_num at dl du ⊢; linarith
    have q2 : ((Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4)) / tn) ^ 2 < (0.38545:ℝ) ^ 2 := by
      rw [hq, div_lt_iff₀ htp2]; norm_num at dl du ⊢; linarith
    have := sq_trick _ _ _ (div_nonneg (by linarith) htpos.le) (by norm_num) (by norm_num) q1 q2
    rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith [this.1, this.2]
  · intro γ
    rw [(hXg γ).1, (hXg γ).2]
    exact not_congr (cos3_iff γ)
  · intro n G hG v
    exact one_defect G hG v
