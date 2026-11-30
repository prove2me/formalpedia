-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.unit_group_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:09:25.969695+00:00
-- url     : https://prove2.me/submissions/c688977a-b73e-4473-994e-6523b5e937c3

import Mathlib

namespace RLT136UN

/-- Prop 3.3 unit calculation: no unit `w = (a + b√17)/2` with `1 < w < 4 + √17`. -/
theorem unit_gap (a b : ℤ) (hpar : a ≡ b [ZMOD 2])
    (hn : a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4)
    (h1 : 1 < ((a : ℝ) + b * Real.sqrt 17) / 2)
    (h2 : ((a : ℝ) + b * Real.sqrt 17) / 2 < 4 + Real.sqrt 17) : False := by
  set s := Real.sqrt 17 with hs
  have hs2 : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs4 : 4 < s := by
    rw [hs, show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5 : s < 5 := by
    rw [hs, show (5:ℝ) = Real.sqrt 25 by rw [show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set w : ℝ := ((a : ℝ) + b * s) / 2
  set w' : ℝ := ((a : ℝ) - b * s) / 2
  have hww : w * w' = 1 ∨ w * w' = -1 := by
    have : w * w' = ((a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2) / 4 := by
      simp only [w, w']; rw [← hs2]; ring
    rcases hn with h | h
    · left; rw [this]; have : ((a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2) = 4 := by exact_mod_cast h
      rw [this]; norm_num
    · right; rw [this]; have : ((a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2) = -4 := by exact_mod_cast h
      rw [this]; norm_num
  have hdiff : (b : ℝ) * s = w - w' := by simp only [w, w']; ring
  have hwpos : 0 < w := by linarith
  -- |w'| < 1
  have hw'abs : w' < 1 ∧ -1 < w' := by
    rcases hww with h | h
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  -- 0 < b s < 2 s
  have hb0 : 0 < (b : ℝ) * s := by rw [hdiff]; linarith [hw'abs.1]
  have hb2 : (b : ℝ) * s < 2 * s := by
    rw [hdiff]
    rcases hww with h | h
    · -- w' = 1/w, w - 1/w < ε₀ - ε₀⁻¹ = 8 < 2s
      have : w - w' < 8 := by nlinarith
      linarith
    · -- w' = -1/w, w + 1/w < ε₀ + ε₀⁻¹ = 2s for 1 < w < ε₀
      -- (w - ε₀)(w - ε₀⁻¹) < 0 i.e. w² + 1 < 2 s w, with ε₀⁻¹ = s - 4
      have hk : (w - (4 + s)) * (w - (s - 4)) < 0 := by
        apply mul_neg_of_neg_of_pos <;> linarith
      have : w ^ 2 + 1 < 2 * s * w := by nlinarith
      have : w - w' = (w ^ 2 + 1) / w := by
        field_simp; nlinarith
      rw [this, div_lt_iff₀ hwpos]; linarith
  have hspos : 0 < s := by linarith
  have hbpos : (0 : ℝ) < b := by
    by_contra h; push Not at h; nlinarith
  have hblt : (b : ℝ) < 2 := by
    by_contra h; push Not at h; nlinarith
  have hb : b = 1 := by
    have : (0 : ℤ) < b := by exact_mod_cast hbpos
    have : b < 2 := by exact_mod_cast hblt
    omega
  subst hb
  have : a ^ 2 = 21 ∨ a ^ 2 = 13 := by omega
  have ha : -5 ≤ a ∧ a ≤ 5 := by
    have h21 : a ^ 2 ≤ 21 := by omega
    constructor <;> nlinarith
  obtain ⟨hl, hu⟩ := ha
  interval_cases a <;> omega

/-- Prop 3.3 trace calculation: a norm-one noncentral quaternion has both trace embeddings in
`(-2, 2)`, which forces `b = 0` and `t = a/2 ∈ {-1, 0, 1}`. -/

local notation "s17" => Real.sqrt 17

def Rep (x : ℝ) (ν : ℤ) : Prop :=
  ∃ a b : ℤ, a ≡ b [ZMOD 2] ∧ a ^ 2 - 17 * b ^ 2 = 4 * ν ∧ x = ((a : ℝ) + b * s17) / 2

lemma s17_sq : s17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma e_inv : (4 + s17)⁻¹ = s17 - 4 := by
  apply inv_eq_of_mul_eq_one_right; nlinarith [s17_sq]

lemma e_gt_one : 1 < 4 + s17 := by have := Real.sqrt_nonneg 17; linarith

lemma rep_mul_e {x : ℝ} {ν : ℤ} (h : Rep x ν) : Rep (x * (4 + s17)) (-ν) := by
  obtain ⟨a, b, hp, hn, rfl⟩ := h
  refine ⟨4 * a + 17 * b, a + 4 * b, ?_, ?_, ?_⟩
  · have := hp; unfold Int.ModEq at *; omega
  · linear_combination (-1 : ℤ) * hn
  · push_cast; linear_combination (b / 2 : ℝ) * s17_sq

lemma rep_mul_einv {x : ℝ} {ν : ℤ} (h : Rep x ν) : Rep (x * (4 + s17)⁻¹) (-ν) := by
  rw [e_inv]
  obtain ⟨a, b, hp, hn, rfl⟩ := h
  refine ⟨17 * b - 4 * a, a - 4 * b, ?_, ?_, ?_⟩
  · have := hp; unfold Int.ModEq at *; omega
  · linear_combination (-1 : ℤ) * hn
  · push_cast; linear_combination (b / 2 : ℝ) * s17_sq

lemma rep_neg {x : ℝ} {ν : ℤ} (h : Rep x ν) : Rep (-x) ν := by
  obtain ⟨a, b, hp, hn, rfl⟩ := h
  refine ⟨-a, -b, ?_, ?_, ?_⟩
  · have := hp; unfold Int.ModEq at *; omega
  · linear_combination hn
  · push_cast; ring

lemma rep_zpow {x : ℝ} {ν : ℤ} (h : Rep x ν) (k : ℤ) :
    Rep (x * (4 + s17) ^ k) (if Even k then ν else -ν) := by
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
    have := rep_mul_e ih
    rw [zpow_add_one₀ (by linarith [e_gt_one]), ← mul_assoc]
    convert this using 1
    by_cases hk : Even (k : ℤ)
    · have : ¬ Even ((k : ℤ) + 1) := by rw [Int.even_add_one]; exact not_not.2 hk
      rw [if_pos hk, if_neg this]
    · have : Even ((k : ℤ) + 1) := by rw [Int.even_add_one]; exact hk
      rw [if_neg hk, if_pos this, neg_neg]
  | pred k ih =>
    have := rep_mul_einv ih
    rw [zpow_sub_one₀ (by linarith [e_gt_one]), ← mul_assoc]
    convert this using 1
    by_cases hk : Even (-(k : ℤ))
    · have : ¬ Even (-(k : ℤ) - 1) := by rw [Int.even_sub_one]; exact not_not.2 hk
      rw [if_pos hk, if_neg this]
    · have : Even (-(k : ℤ) - 1) := by rw [Int.even_sub_one]; exact hk
      rw [if_neg hk, if_pos this, neg_neg]

lemma irr : Irrational s17 := Nat.Prime.irrational_sqrt (by norm_num)

lemma coords_eq {a b c d : ℤ} (h : ((a : ℝ) + b * s17) / 2 = ((c : ℝ) + d * s17) / 2) :
    a = c ∧ b = d := by
  by_cases hbd : b = d
  · subst hbd
    refine ⟨?_, rfl⟩
    have : (a : ℝ) = c := by linarith
    exact_mod_cast this
  · exfalso
    have hne : ((b : ℝ) - d) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hbd)
    apply irr
    refine ⟨((c - a : ℤ) : ℚ) / ((b - d : ℤ) : ℚ), ?_⟩
    push_cast
    field_simp
    linarith

lemma rep_unique {x : ℝ} {ν μ : ℤ} (h1 : Rep x ν) (h2 : Rep x μ) : ν = μ := by
  obtain ⟨a, b, -, hn, rfl⟩ := h1
  obtain ⟨c, d, -, hm, hx⟩ := h2
  obtain ⟨rfl, rfl⟩ := coords_eq hx
  linarith

lemma rep_ne_zero {x : ℝ} {ν : ℤ} (hν : ν = 1 ∨ ν = -1) (h : Rep x ν) : x ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, -, hn, hx⟩ := h
  have := coords_eq (a := a) (b := b) (c := 0) (d := 0) (by rw [← hx]; simp)
  obtain ⟨rfl, rfl⟩ := this
  rcases hν with rfl | rfl <;> simp at hn

lemma rep_pm {x : ℝ} {ν : ℤ} (hν : ν = 1 ∨ ν = -1) (h : Rep x ν) :
    ∀ ν', ν' = ν ∨ ν' = -ν → (ν' = 1 ∨ ν' = -1) := by
  rintro ν' (rfl | rfl) <;> rcases hν with rfl | rfl <;> simp

theorem unit_structure (a b : ℤ) (hp : a ≡ b [ZMOD 2])
    (hn : a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4) :
    ∃ (s : ℝ) (k : ℤ), (s = 1 ∨ s = -1) ∧ ((a : ℝ) + b * s17) / 2 = s * (4 + s17) ^ k := by
  set w := ((a : ℝ) + b * s17) / 2 with hw
  obtain ⟨ν, hν, hrep⟩ : ∃ ν : ℤ, (ν = 1 ∨ ν = -1) ∧ Rep w ν := by
    rcases hn with h | h
    · exact ⟨1, Or.inl rfl, a, b, hp, by linarith, rfl⟩
    · exact ⟨-1, Or.inr rfl, a, b, hp, by linarith, rfl⟩
  have hw0 := rep_ne_zero hν hrep
  have habs : Rep |w| ν := by
    rcases abs_choice w with h | h <;> rw [h]
    · exact hrep
    · exact rep_neg hrep
  have hpos : 0 < |w| := abs_pos.2 hw0
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hpos e_gt_one
  have he : 0 < 4 + s17 := by linarith [e_gt_one]
  set u := |w| * (4 + s17) ^ (-n) with hu
  have hrepu := rep_zpow habs (-n)
  have hu1 : 1 ≤ u := by
    rw [hu, zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (zpow_pos he n)]; linarith
  have hu2 : u < 4 + s17 := by
    rw [hu, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (zpow_pos he n), mul_comm, ← zpow_add_one₀ he.ne']
    linarith
  have hu_eq : u = 1 := by
    rcases eq_or_lt_of_le hu1 with h | h
    · exact h.symm
    · exfalso
      obtain ⟨a', b', hp', hn', hx'⟩ := hrepu
      have hν' : (if Even (-n) then ν else -ν) = 1 ∨ (if Even (-n) then ν else -ν) = -1 := by
        split_ifs <;> rcases hν with rfl | rfl <;> simp
      refine unit_gap a' b' hp' ?_ (by rw [← hx']; exact h) (by rw [← hx']; exact hu2)
      rcases hν' with h1 | h1 <;> rw [h1] at hn' <;> [left; right] <;> linarith
  have : |w| = (4 + s17) ^ n := by
    have h2 : |w| = u * (4 + s17) ^ n := by
      rw [hu, mul_assoc, ← zpow_add₀ he.ne', neg_add_cancel, zpow_zero, mul_one]
    rw [h2, hu_eq, one_mul]
  rcases abs_choice w with h | h
  · exact ⟨1, n, Or.inl rfl, by rw [← h, this, one_mul]⟩
  · exact ⟨-1, n, Or.inr rfl, by rw [show w = -|w| by rw [h]; ring, this]; ring⟩

theorem totally_positive_square (a b : ℤ) (hp : a ≡ b [ZMOD 2])
    (hn : a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4)
    (h1 : 0 < ((a : ℝ) + b * s17) / 2) (h2 : 0 < ((a : ℝ) - b * s17) / 2) :
    ∃ k : ℤ, ((a : ℝ) + b * s17) / 2 = ((4 + s17) ^ k) ^ 2 := by
  have he : 0 < 4 + s17 := by linarith [e_gt_one]
  obtain ⟨s, n, hs, hw⟩ := unit_structure a b hp hn
  have hs1 : s = 1 := by
    rcases hs with rfl | rfl
    · rfl
    · exfalso; rw [hw] at h1; have := zpow_pos he n; linarith
  subst hs1
  have hnorm : a ^ 2 - 17 * b ^ 2 = 4 := by
    rcases hn with h | h
    · exact h
    · exfalso
      have hprod : ((a : ℝ) + b * s17) / 2 * (((a : ℝ) - b * s17) / 2) = -1 := by
        have : ((a : ℝ) ^ 2 - 17 * b ^ 2) = -4 := by exact_mod_cast h
        nlinarith [s17_sq]
      nlinarith [mul_pos h1 h2]
  have hr1 : Rep (((a : ℝ) + b * s17) / 2) 1 := ⟨a, b, hp, by linarith, rfl⟩
  have hr2 := rep_zpow (x := 1) (ν := 1) ⟨2, 0, by decide, by norm_num, by norm_num⟩ n
  rw [one_mul, ← one_mul ((4 + s17) ^ n), ← hw] at hr2
  have := rep_unique hr1 hr2
  have hev : Even n := by
    by_contra hne; rw [if_neg hne] at this; omega
  obtain ⟨k, rfl⟩ := hev
  exact ⟨k, by rw [hw, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm]; push_cast; ring_nf⟩

end RLT136UN

theorem solution :
    (∀ a b : ℤ, a ≡ b [ZMOD 2] → (a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4) →
      ∃ (s : ℝ) (k : ℤ), (s = 1 ∨ s = -1) ∧
        ((a : ℝ) + b * Real.sqrt 17) / 2 = s * (4 + Real.sqrt 17) ^ k) ∧
    (∀ a b : ℤ, a ≡ b [ZMOD 2] → (a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4) →
      0 < ((a : ℝ) + b * Real.sqrt 17) / 2 → 0 < ((a : ℝ) - b * Real.sqrt 17) / 2 →
      ∃ k : ℤ, ((a : ℝ) + b * Real.sqrt 17) / 2 = ((4 + Real.sqrt 17) ^ k) ^ 2) :=
  ⟨RLT136UN.unit_structure, RLT136UN.totally_positive_square⟩
