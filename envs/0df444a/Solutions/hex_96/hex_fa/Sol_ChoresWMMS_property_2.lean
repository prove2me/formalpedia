-- Prove2me | solution 1 for ChoresWMMS.property_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:06:52.084055+00:00
-- url     : https://prove2.me/submissions/5c049c3d-f397-43c4-93b8-b30459d2f5f0

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ChoresWMMS
open Finset

namespace P2

lemma weight_pos (k j : ℕ) : 0 < T4.weight k j := by
  unfold T4.weight; split_ifs <;> positivity

lemma itemGroup_of_isM2 {k i : ℕ} (x : T4Item k) (h : T4.isM2 i x = true) :
    T4.itemGroup x = i := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp [T4.isM2, T4.itemGroup] at h ⊢
  omega

lemma cost_M2_own {k i : ℕ} (x : T4Item k) (h : T4.isM2 (i + 1) x = true) :
    T4.cost k (i + 1) x = T4.weight k (i + 1) := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp [T4.isM2] at h
  simp only [T4.cost]
  rw [if_neg (by omega), if_pos (by omega)]

lemma cost_M2_lower {k i : ℕ} (x : T4Item k) (h : T4.isM2 (i + 1) x = true) :
    T4.cost k i x = T4.weight k (i + 1) / 2 := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp [T4.isM2] at h
  simp only [T4.cost]
  rw [if_neg (by omega), if_neg (by omega), show (g : ℕ) + 2 = i + 1 by omega]

lemma cost_far {k i : ℕ} (x : T4Item k) (h : i + 1 < T4.itemGroup x) :
    T4.cost k i x = T4.cost k (i + 1) x := by
  rcases x with _ | ⟨g, _ | _⟩
  · simp [T4.itemGroup] at h
  · simp only [T4.itemGroup] at h
    simp only [T4.cost]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp only [T4.itemGroup] at h
    simp only [T4.cost]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma cost_far_pos {k i : ℕ} (x : T4Item k) (h : i + 1 < T4.itemGroup x) :
    0 < T4.cost k i x := by
  rcases x with _ | ⟨g, _ | _⟩
  · simp [T4.itemGroup] at h
  · simp only [T4.itemGroup] at h
    simp only [T4.cost]
    rw [if_neg (by omega), if_neg (by omega)]
    exact weight_pos _ _
  · simp only [T4.itemGroup] at h
    simp only [T4.cost]
    rw [if_neg (by omega), if_neg (by omega)]
    have := weight_pos k (g.val + 2)
    positivity

lemma pair_le_one {N M : Type} [Fintype N] [DecidableEq N] (X : FractionalAllocation N M)
    (a b : N) (hab : a ≠ b) (x : M) : X.f a x + X.f b x ≤ 1 := by
  rw [← X.sum_one x, ← Finset.sum_pair (f := fun c => X.f c x) hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun c _ _ => X.nonneg c x)

lemma sum_mul_ite {M : Type} [Fintype M] [DecidableEq M] (g : M → ℝ) (e : M) (K : ℝ) :
    ∑ x, g x * (if x = e then K else 0) = g e * K := by
  simp [mul_ite, Finset.sum_ite_eq']

end P2

end ChoresWMMS

open ChoresWMMS ChoresWMMS.P2 Finset in
theorem solution (k : ℕ) [NeZero k] (X : FractionalAllocation (T4Agent k) (T4Item k))
    (i : ℕ) (a b : T4Agent k) (ha : T4.agentGroup a = i) (hb : T4.agentGroup b = i + 1)
    (e e' : T4Item k) (he : i + 1 < T4.itemGroup e) (he' : T4.isM2 (i + 1) e' = true) :
    ∃ X' : FractionalAllocation (T4Agent k) (T4Item k),
      (∀ c, fracCost (thm4Instance k) X' c ≤ fracCost (thm4Instance k) X c) ∧
      (X'.f a e = 0 ∨ X'.f b e' = 0) ∧
      (∀ c x, (c ≠ a ∧ c ≠ b) ∨ (x ≠ e ∧ x ≠ e') → X'.f c x = X.f c x) := by
  classical
  have hab : a ≠ b := by intro h; rw [h] at ha; omega
  have hee : e ≠ e' := by
    intro h; rw [h, itemGroup_of_isM2 e' he'] at he; omega
  set c := T4.cost k i e with hc
  set d := T4.weight k (i + 1) with hd
  have hc0 : 0 < c := cost_far_pos e he
  have hd0 : 0 < d := weight_pos _ _
  set t := min (X.f b e') (X.f a e * c / d) with ht
  set s := t * d / c with hs
  have ht0 : 0 ≤ t := le_min (X.nonneg _ _) (by have := X.nonneg a e; positivity)
  have htb : t ≤ X.f b e' := min_le_left _ _
  have hsa : s ≤ X.f a e := by
    have : t ≤ X.f a e * c / d := min_le_right _ _
    rw [hs, div_le_iff₀ hc0]
    rw [le_div_iff₀ hd0] at this
    linarith
  have hs0 : 0 ≤ s := by positivity
  have hcs : c * s = t * d := by rw [hs]; field_simp
  let F : T4Agent k → T4Item k → ℝ := fun c' x =>
    X.f c' x + (if x = e then s * ((if c' = b then 1 else 0) - (if c' = a then 1 else 0)) else 0)
      + (if x = e' then t * ((if c' = a then 1 else 0) - (if c' = b then 1 else 0)) else 0)
  have hF : ∀ c' x, F c' x =
      if c' = a ∧ x = e then X.f a e - s else if c' = b ∧ x = e then X.f b e + s
      else if c' = a ∧ x = e' then X.f a e' + t else if c' = b ∧ x = e' then X.f b e' - t
      else X.f c' x := by
    intro c' x
    simp only [F]
    by_cases h1 : c' = a
    · subst h1
      by_cases h2 : x = e
      · subst h2; simp [hab, hee, sub_eq_add_neg]
      · by_cases h3 : x = e'
        · subst h3; simp [hab, h2]
        · simp [h2, h3]
    · by_cases h1' : c' = b
      · subst h1'
        by_cases h2 : x = e
        · subst h2; simp [hab, hee, h1]
        · by_cases h3 : x = e'
          · subst h3; simp [h1, h2, sub_eq_add_neg]
          · simp [h2, h3]
      · simp [h1, h1']
  have P1 : ∀ c' x, 0 ≤ F c' x := by
    intro c' x
    rw [hF]
    split_ifs with h1 h2 h3 h4
    · linarith
    · linarith [X.nonneg b e]
    · linarith [X.nonneg a e']
    · linarith
    · exact X.nonneg _ _
  have P2 : ∀ c' x, F c' x ≤ 1 := by
    intro c' x
    rw [hF]
    have h1 := pair_le_one X a b hab e
    have h2 := pair_le_one X a b hab e'
    split_ifs with g1 g2 g3 g4
    · linarith [X.nonneg b e]
    · linarith
    · linarith
    · linarith [X.le_one b e']
    · exact X.le_one _ _
  have P3 : ∀ x, ∑ c', F c' x = 1 := by
    intro x
    simp only [F, Finset.sum_add_distrib, X.sum_one]
    by_cases h2 : x = e
    · subst h2
      simp [hee, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    · by_cases h3 : x = e'
      · subst h3
        simp [h2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      · simp [h2, h3]
  refine ⟨⟨F, P1, P2, P3⟩, ?_, ?_, ?_⟩
  · intro c'
    have hcost : fracCost (thm4Instance k) ⟨F, P1, P2, P3⟩ c' = fracCost (thm4Instance k) X c'
        + (thm4Instance k).v c' e * (s * ((if c' = b then 1 else 0) - (if c' = a then 1 else 0)))
        + (thm4Instance k).v c' e' * (t * ((if c' = a then 1 else 0) - (if c' = b then 1 else 0))) := by
      simp only [fracCost, F, mul_add, Finset.sum_add_distrib, sum_mul_ite]
    rw [hcost]
    have hva : (thm4Instance k).v a e = c := by
      show T4.cost k (T4.agentGroup a) e = c; rw [ha]
    have hvb : (thm4Instance k).v b e = c := by
      show T4.cost k (T4.agentGroup b) e = c; rw [hb, ← cost_far e he]
    have hva' : (thm4Instance k).v a e' = d / 2 := by
      show T4.cost k (T4.agentGroup a) e' = d / 2; rw [ha, cost_M2_lower e' he']
    have hvb' : (thm4Instance k).v b e' = d := by
      show T4.cost k (T4.agentGroup b) e' = d; rw [hb, cost_M2_own e' he']
    by_cases h1 : c' = a
    · subst h1
      simp only [hab, if_true, if_false, hva, hva']
      nlinarith
    · by_cases h2 : c' = b
      · subst h2
        simp only [h1, if_true, if_false, hvb, hvb']
        nlinarith
      · simp [h1, h2]
  · show F a e = 0 ∨ F b e' = 0
    rw [hF, hF]
    simp only [true_and, if_true, hab, if_false, hee, and_true, and_self]
    rcases le_total (X.f b e') (X.f a e * c / d) with h | h
    · right
      have : t = X.f b e' := min_eq_left h
      simp [Ne.symm hab, Ne.symm hee, this]
    · left
      have : t = X.f a e * c / d := min_eq_right h
      rw [hs, this]; field_simp; ring
  · intro c' x hx
    show F c' x = X.f c' x
    rw [hF]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]
