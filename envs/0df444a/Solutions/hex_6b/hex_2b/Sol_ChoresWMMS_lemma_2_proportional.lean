-- Prove2me | solution 1 for ChoresWMMS.lemma_2_proportional
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:38:51.004492+00:00
-- url     : https://prove2.me/submissions/24bee67e-1b5b-405f-9702-85d963e03502

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false

noncomputable section




namespace ChoresWMMS

open Finset

namespace L2

open T4

theorem sum_items {β : Type} [AddCommMonoid β] {k : ℕ} (F : T4Item k → β) :
    ∑ x, F x = F (Sum.inl ()) + ∑ g : Fin (k - 1),
      ((∑ p : Fin ((2 ^ k) ^ (g.val + 1) / 2), F (Sum.inr ⟨g, Sum.inl p⟩)) +
        ∑ q : Fin ((2 ^ k) ^ (g.val + 1)), F (Sum.inr ⟨g, Sum.inr q⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_sum_type]

theorem sum_agents {β : Type} [AddCommMonoid β] {k : ℕ} (G : T4Agent k → β) :
    ∑ a, G a = ∑ g : Fin k, ∑ j : Fin ((2 ^ k) ^ g.val), G ⟨g, j⟩ := by
  rw [Fintype.sum_sigma]

abbrev Cls (k : ℕ) : Type := Fin 3 ⊕ (Fin (k - 1) × Bool)

theorem sum_cls {β : Type} [AddCommMonoid β] {k : ℕ} (F : Cls k → β) :
    ∑ c, F c = F (Sum.inl 0) + F (Sum.inl 1) + F (Sum.inl 2) +
      ∑ g : Fin (k - 1), (F (Sum.inr (g, false)) + F (Sum.inr (g, true))) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  congr 1
  apply Finset.sum_congr rfl; intro g _; rw [add_comm]

/-- The class of an item, from the viewpoint of group `j`: `0` = the items of `B_j` (for
`j = 1`: the item of `M_1`), `1` = `M_j^2`, `2` = `T'_j`, `(g, false)` = `M_{g+2}^1` and
`(g, true)` = `M_{g+2}^2` for blocks `g + 2 > j`. -/
def kap (k j : ℕ) : T4Item k → Cls k
  | Sum.inl _ => Sum.inl 0
  | Sum.inr ⟨g, Sum.inl p⟩ =>
      if g.val + 2 < j then Sum.inl 0
      else if g.val + 2 = j then (if p.val < tSize k j then Sum.inl 0 else Sum.inl 2)
      else Sum.inr (g, false)
  | Sum.inr ⟨g, Sum.inr _⟩ =>
      if g.val + 2 < j then Sum.inl 0
      else if g.val + 2 = j then Sum.inl 1
      else Sum.inr (g, true)

/-- The unit cost of a class. -/
def uu (k j : ℕ) : Cls k → ℝ
  | Sum.inl i => if i = 0 then (if j = 1 then 1 else 2 * weight k j)
      else if i = 1 then weight k j else 0
  | Sum.inr (g, b) => if b then weight k (g.val + 2) / 2 else weight k (g.val + 2)

theorem cost_eq_uu (k j : ℕ) (x : T4Item k) : cost k j x = uu k j (kap k j x) := by
  rcases x with u | ⟨g, p | q⟩
  · simp only [cost, kap, uu]; simp
  · simp only [cost, kap]
    split_ifs <;> simp_all [uu] <;> omega
  · simp only [cost, kap]
    split_ifs <;> simp_all [uu] <;> omega

/-- Slots of a group-`i` agent for the items of `B_j`: `w_i / (2 w_j)`. -/
def slotB (k j i : ℕ) : ℕ := if i = 1 then 2 ^ ((k - 1) * (j - 1)) else 2 ^ ((k - 1) * (j - i) - 1)

/-- Slots of agent `b` for class `c`, from the viewpoint of group `j`. -/
def ss (k j : ℕ) : Cls k → T4Agent k → ℕ
  | Sum.inl i, b =>
      if i = 0 then (if j = 1 then (if agentGroup b = 1 then 1 else 0)
        else (if agentGroup b < j then slotB k j (agentGroup b) else 0))
      else if i = 1 then (if 2 ≤ j ∧ agentGroup b = j then 1 else 0)
      else (if 2 ≤ j ∧ agentGroup b = j ∧ b.2.val = 0 then (2 ^ k) ^ (j - 1) else 0)
  | Sum.inr (g, false), b =>
      if j < g.val + 2 ∧ agentGroup b = g.val + 2 ∧ b.2.val < (2 ^ k) ^ (g.val + 1) / 2 then 1
      else 0
  | Sum.inr (g, true), b =>
      if j < g.val + 2 ∧ agentGroup b = g.val + 2 ∧ (2 ^ k) ^ (g.val + 1) / 2 ≤ b.2.val then 2
      else 0

theorem pow_key (a b c e f : ℕ) (h : a + 1 + b + f = e + c) :
    (2 : ℝ) ^ a * (2 * (2 ^ b / 2 ^ c)) = 2 ^ e / 2 ^ f := by
  have : (2 : ℝ) ^ a * (2 * (2 ^ b / 2 ^ c)) = 2 ^ (a + 1 + b) / 2 ^ c := by
    rw [pow_add, pow_add, pow_one]; ring
  rw [this, div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add, h]

theorem slotB_mul (k j i : ℕ) (hk : 2 ≤ k) (hi : 1 ≤ i) (hij : i < j) :
    (slotB k j i : ℝ) * (2 * weight k j) = weight k i := by
  unfold slotB weight
  rw [if_neg (by omega : ¬ (j = 1))]
  simp only [← pow_mul]
  push_cast
  have hk1 : 1 ≤ k := by omega
  have hji : 1 ≤ j - i := by omega
  have hk1' : 1 ≤ k - 1 := by omega
  split_ifs with h1
  · subst h1
    rw [show (1 : ℝ) = 2 ^ 0 / 2 ^ 0 by simp]
    apply pow_key
    have h3 : 1 ≤ j - 1 := by omega
    zify [hk1, h3, (by omega : 2 ≤ j), (by omega : 1 ≤ j)]
    ring
  · have h3 : 1 ≤ (k - 1) * (j - i) := Nat.mul_le_mul hk1' hji
    apply pow_key
    zify [hk1, h3, (by omega : 2 ≤ j), (by omega : 1 ≤ j), (by omega : 2 ≤ i),
      (by omega : i ≤ j), hi]
    ring

theorem agentGroup_le (k : ℕ) (b : T4Agent k) : 1 ≤ agentGroup b ∧ agentGroup b ≤ k := by
  unfold agentGroup; have := b.1.isLt; omega

theorem blk_sum (k j : ℕ) (hj : 1 ≤ j) (b : T4Agent k) :
    ∑ g : Fin (k - 1), ((ss k j (Sum.inr (g, false)) b : ℝ) * uu k j (Sum.inr (g, false)) +
      (ss k j (Sum.inr (g, true)) b : ℝ) * uu k j (Sum.inr (g, true))) =
      if j < agentGroup b then weight k (agentGroup b) else 0 := by
  obtain ⟨h1, h2⟩ := agentGroup_le k b
  by_cases hjb : j < agentGroup b
  · rw [if_pos hjb]
    have hg0 : agentGroup b - 2 < k - 1 := by omega
    rw [Finset.sum_eq_single_of_mem (⟨agentGroup b - 2, hg0⟩ : Fin (k - 1)) (Finset.mem_univ _)]
    · have e : agentGroup b - 2 + 2 = agentGroup b := by omega
      simp only [ss, uu, e, hjb, true_and, if_true, Bool.false_eq_true, if_false]
      by_cases hlt : (b.2.val : ℕ) < (2 ^ k) ^ (agentGroup b - 2 + 1) / 2
      · rw [if_pos hlt, if_neg (not_le.mpr hlt)]; simp
      · rw [if_neg hlt, if_pos (not_lt.mp hlt)]; push_cast; ring
    · intro g _ hg
      have hne : agentGroup b ≠ g.val + 2 := by
        intro h; apply hg; apply Fin.ext; show g.val = agentGroup b - 2; omega
      simp [ss, hne]
  · rw [if_neg hjb]
    apply Finset.sum_eq_zero
    intro g _
    have : ¬ (j < g.val + 2 ∧ agentGroup b = g.val + 2) := by omega
    simp only [ss]
    rw [if_neg (by tauto), if_neg (by tauto)]
    simp

theorem cap_eq (k j : ℕ) (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) (b : T4Agent k) :
    ∑ c, (ss k j c b : ℝ) * uu k j c = weight k (agentGroup b) := by
  rw [sum_cls, blk_sum k j hj1 b]
  obtain ⟨h1, h2⟩ := agentGroup_le k b
  simp only [ss, uu]
  simp only [Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, if_true, if_false, mul_zero, add_zero]
  by_cases hj : j = 1
  · subst hj
    simp only [if_true, show ¬ (2 ≤ 1) by omega, false_and, if_false]
    by_cases hb : agentGroup b = 1
    · rw [hb]; simp [weight]
    · rw [if_neg hb, if_pos (by omega)]; simp
  · rw [if_neg hj, if_neg hj]
    rcases lt_trichotomy (agentGroup b) j with hlt | heq | hgt
    · rw [if_pos hlt, if_neg (by omega), if_neg (by omega), slotB_mul k j _ hk h1 hlt]
      simp
    · rw [if_neg (by omega), if_pos ⟨by omega, heq⟩, if_neg (by omega), heq]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_pos hgt]; simp

end L2

end ChoresWMMS





namespace ChoresWMMS

open Finset

namespace L2

open T4

def cntI (k j : ℕ) (c : Cls k) : ℕ := ∑ x : T4Item k, if kap k j x = c then 1 else 0
def cntS (k j : ℕ) (c : Cls k) : ℕ := ∑ b : T4Agent k, ss k j c b

theorem sum_fin_lt (m t : ℕ) : (∑ i : Fin m, if i.val < t then 1 else 0 : ℕ) = min t m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < t then 1 else 0) m, Finset.sum_boole]
  rw [show (range m).filter (fun i => i < t) = range (min t m) by ext; simp; omega]
  simp

theorem sum_fin_ge (m t : ℕ) : (∑ i : Fin m, if t ≤ i.val then 2 else 0 : ℕ) = 2 * (m - t) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if t ≤ i then 2 else 0) m, ← Finset.sum_filter]
  rw [show (range m).filter (fun i => t ≤ i) = Ico t m by ext; simp; omega]
  simp [mul_comm]

theorem ind_blk_p (k j : ℕ) (g g0 : Fin (k - 1)) (b0 : Bool) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)) :
    (if kap k j (Sum.inr ⟨g, Sum.inl p⟩) = Sum.inr (g0, b0) then 1 else 0 : ℕ) =
      if g = g0 ∧ j < g0.val + 2 ∧ b0 = false then 1 else 0 := by
  simp only [kap]
  by_cases h1 : g.val + 2 < j
  · simp only [if_pos h1]; simp
    rintro rfl; omega
  · simp only [if_neg h1]
    by_cases h2 : g.val + 2 = j
    · simp only [if_pos h2]
      rw [if_neg (by split_ifs <;> simp), if_neg (by rintro ⟨rfl, h, _⟩; omega)]
    · simp only [if_neg h2]
      by_cases hg : g = g0 <;> cases b0 <;> simp [hg] <;> omega

theorem ind_blk_q (k j : ℕ) (g g0 : Fin (k - 1)) (b0 : Bool) (q : Fin ((2 ^ k) ^ (g.val + 1))) :
    (if kap k j (Sum.inr ⟨g, Sum.inr q⟩) = Sum.inr (g0, b0) then 1 else 0 : ℕ) =
      if g = g0 ∧ j < g0.val + 2 ∧ b0 = true then 1 else 0 := by
  simp only [kap]
  by_cases h1 : g.val + 2 < j
  · simp only [if_pos h1]; simp
    rintro rfl; omega
  · simp only [if_neg h1]
    by_cases h2 : g.val + 2 = j
    · simp only [if_pos h2]
      simp
      rintro rfl; omega
    · simp only [if_neg h2]
      by_cases hg : g = g0 <;> cases b0 <;> simp [hg] <;> omega

theorem cntI_blk (k j : ℕ) (g0 : Fin (k - 1)) (b0 : Bool) :
    cntI k j (Sum.inr (g0, b0)) = if j < g0.val + 2 then
      (if b0 then (2 ^ k) ^ (g0.val + 1) else (2 ^ k) ^ (g0.val + 1) / 2) else 0 := by
  unfold cntI
  rw [sum_items]
  simp only [ind_blk_p, ind_blk_q]
  have h0 : (if kap k j (Sum.inl ()) = Sum.inr (g0, b0) then 1 else 0 : ℕ) = 0 := by simp [kap]
  rw [h0, zero_add, Finset.sum_eq_single g0]
  · simp only [true_and, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    cases b0 <;> split_ifs <;> simp_all
  · intro g _ hg; simp [hg]
  · simp

theorem even_pow (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : (2 ^ k) ^ m % 2 = 0 :=
  Nat.even_iff.mp (Nat.even_pow.mpr ⟨Nat.even_pow.mpr ⟨even_two, by omega⟩, by omega⟩)

theorem cntS_blk (k j : ℕ) (hk : 1 ≤ k) (g0 : Fin (k - 1)) (b0 : Bool) :
    cntS k j (Sum.inr (g0, b0)) = if j < g0.val + 2 then
      (if b0 then (2 ^ k) ^ (g0.val + 1) else (2 ^ k) ^ (g0.val + 1) / 2) else 0 := by
  have hg0 := g0.isLt
  unfold cntS
  rw [sum_agents, Finset.sum_eq_single (⟨g0.val + 1, by omega⟩ : Fin k)]
  · have ev := even_pow k (g0.val + 1) hk (by omega)
    by_cases hj : j < g0.val + 2
    · cases b0
      · simp only [ss, agentGroup, hj, true_and, if_true, show g0.val + 1 + 1 = g0.val + 2 by omega,
          Bool.false_eq_true, if_false]
        rw [sum_fin_lt]; omega
      · simp only [ss, agentGroup, hj, true_and, if_true, show g0.val + 1 + 1 = g0.val + 2 by omega]
        rw [sum_fin_ge]; omega
    · cases b0 <;> simp [ss, hj]
  · intro g _ hg
    apply Finset.sum_eq_zero
    intro idx _
    have hne : g.val + 1 ≠ g0.val + 2 := by
      intro h; apply hg; apply Fin.ext; show g.val = g0.val + 1; omega
    cases b0 <;> simp [ss, agentGroup] <;> intros <;> omega
  · simp

theorem ind1_p (k j : ℕ) (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)) :
    (if kap k j (Sum.inr ⟨g, Sum.inl p⟩) = Sum.inl 1 then 1 else 0 : ℕ) = 0 := by
  simp only [kap]; split_ifs <;> simp_all

theorem ind1_q (k j : ℕ) (g : Fin (k - 1)) (q : Fin ((2 ^ k) ^ (g.val + 1))) :
    (if kap k j (Sum.inr ⟨g, Sum.inr q⟩) = Sum.inl 1 then 1 else 0 : ℕ) =
      if g.val + 2 = j then 1 else 0 := by
  simp only [kap]
  by_cases h1 : g.val + 2 < j
  · simp only [if_pos h1]; simp; omega
  · simp only [if_neg h1]; by_cases h2 : g.val + 2 = j <;> simp [h2]

theorem ind2_p (k j : ℕ) (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)) :
    (if kap k j (Sum.inr ⟨g, Sum.inl p⟩) = Sum.inl 2 then 1 else 0 : ℕ) =
      if g.val + 2 = j ∧ tSize k j ≤ p.val then 1 else 0 := by
  simp only [kap]
  by_cases h1 : g.val + 2 < j
  · simp only [if_pos h1]; simp; omega
  · simp only [if_neg h1]
    by_cases h2 : g.val + 2 = j
    · simp only [if_pos h2]; by_cases h3 : p.val < tSize k j <;> simp [h3, h2] <;> omega
    · simp [h2]

theorem ind2_q (k j : ℕ) (g : Fin (k - 1)) (q : Fin ((2 ^ k) ^ (g.val + 1))) :
    (if kap k j (Sum.inr ⟨g, Sum.inr q⟩) = Sum.inl 2 then 1 else 0 : ℕ) = 0 := by
  simp only [kap]; split_ifs <;> simp_all

theorem cntI_one (k j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    cntI k j (Sum.inl 1) = (2 ^ k) ^ (j - 1) := by
  unfold cntI
  rw [sum_items]
  simp only [ind1_p, ind1_q, sum_const_zero, zero_add, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h0 : (if kap k j (Sum.inl ()) = Sum.inl 1 then 1 else 0 : ℕ) = 0 := by simp [kap]
  rw [h0, zero_add, Finset.sum_eq_single (⟨j - 2, by omega⟩ : Fin (k - 1))]
  · simp only [show j - 2 + 2 = j by omega, if_true]; congr 1; omega
  · intro g _ hg
    have : g.val + 2 ≠ j := by intro h; apply hg; apply Fin.ext; show g.val = j - 2; omega
    simp [this]
  · simp

theorem cntI_one' (k : ℕ) : cntI k 1 (Sum.inl 1) = 0 := by
  unfold cntI
  rw [sum_items]
  simp only [ind1_p, ind1_q, sum_const_zero, zero_add, show ∀ g : Fin (k - 1), g.val + 2 ≠ 1 by
    intro g; omega, if_false, sum_const_zero, add_zero]
  simp [kap]

theorem cntS_one (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    cntS k j (Sum.inl 1) = if 2 ≤ j then (2 ^ k) ^ (j - 1) else 0 := by
  unfold cntS
  rw [sum_agents, Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin k)]
  · simp only [ss, agentGroup, show j - 1 + 1 = j by omega, and_true, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
    split_ifs <;> simp
  · intro g _ hg
    have : g.val + 1 ≠ j := by intro h; apply hg; apply Fin.ext; show g.val = j - 1; omega
    simp [ss, agentGroup, this]
  · simp

theorem cntI_two_le (k j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    cntI k j (Sum.inl 2) ≤ (2 ^ k) ^ (j - 1) := by
  unfold cntI
  rw [sum_items]
  simp only [ind2_p, ind2_q, sum_const_zero, add_zero]
  have h0 : (if kap k j (Sum.inl ()) = Sum.inl 2 then 1 else 0 : ℕ) = 0 := by simp [kap]
  rw [h0, zero_add, Finset.sum_eq_single (⟨j - 2, by omega⟩ : Fin (k - 1))]
  · calc _ ≤ ∑ p : Fin ((2 ^ k) ^ (j - 2 + 1) / 2), (1 : ℕ) := by
          apply Finset.sum_le_sum; intro p _; split_ifs <;> simp
      _ ≤ _ := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          rw [show j - 2 + 1 = j - 1 by omega]; omega
  · intro g _ hg
    have : g.val + 2 ≠ j := by intro h; apply hg; apply Fin.ext; show g.val = j - 2; omega
    simp [this]
  · simp

theorem cntI_two' (k : ℕ) : cntI k 1 (Sum.inl 2) = 0 := by
  unfold cntI
  rw [sum_items]
  simp only [ind2_p, ind2_q, show ∀ g : Fin (k - 1), g.val + 2 ≠ 1 by intro g; omega, false_and,
    if_false, sum_const_zero, add_zero]
  simp [kap]

theorem cntS_two (k j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    cntS k j (Sum.inl 2) = (2 ^ k) ^ (j - 1) := by
  unfold cntS
  rw [sum_agents, Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin k)]
  · rw [Finset.sum_eq_single (⟨0, by positivity⟩ : Fin ((2 ^ k) ^ (j - 1)))]
    · simp [ss, agentGroup, show j - 1 + 1 = j by omega, hj2]
    · intro i _ hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [ss, this]
    · simp
  · intro g _ hg
    have : g.val + 1 ≠ j := by intro h; apply hg; apply Fin.ext; show g.val = j - 1; omega
    simp [ss, agentGroup, this]
  · simp

theorem ind0_p (k j : ℕ) (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)) :
    (if kap k j (Sum.inr ⟨g, Sum.inl p⟩) = Sum.inl 0 then 1 else 0 : ℕ) =
      if g.val + 2 < j then 1 else if g.val + 2 = j ∧ p.val < tSize k j then 1 else 0 := by
  simp only [kap]
  by_cases h1 : g.val + 2 < j
  · simp only [if_pos h1]; simp
  · simp only [if_neg h1]
    by_cases h2 : g.val + 2 = j
    · simp only [if_pos h2]; by_cases h3 : p.val < tSize k j <;> simp [h3, h2]
    · simp [h2]

theorem ind0_q (k j : ℕ) (g : Fin (k - 1)) (q : Fin ((2 ^ k) ^ (g.val + 1))) :
    (if kap k j (Sum.inr ⟨g, Sum.inr q⟩) = Sum.inl 0 then 1 else 0 : ℕ) =
      if g.val + 2 < j then 1 else 0 := by
  simp only [kap]
  by_cases h1 : g.val + 2 < j
  · simp only [if_pos h1]; simp
  · simp only [if_neg h1]; by_cases h2 : g.val + 2 = j <;> simp [h2]

theorem cntI_zero' (k : ℕ) : cntI k 1 (Sum.inl 0) = 1 := by
  unfold cntI
  rw [sum_items]
  simp only [ind0_p, ind0_q, show ∀ g : Fin (k - 1), ¬ (g.val + 2 < 1) by intro g; omega,
    show ∀ g : Fin (k - 1), g.val + 2 ≠ 1 by intro g; omega, false_and, if_false,
    sum_const_zero, add_zero]
  simp [kap]

/-- Per-block contribution to the class-0 count. -/
def f0 (k j m : ℕ) : ℕ :=
  if m + 2 < j then (2 ^ k) ^ (m + 1) / 2 + (2 ^ k) ^ (m + 1)
  else if m + 2 = j then min (tSize k j) ((2 ^ k) ^ (m + 1) / 2) else 0

theorem sum_ind_lt_t (m t : ℕ) (P : Prop) [Decidable P] :
    (∑ i : Fin m, if P ∧ i.val < t then 1 else 0 : ℕ) = if P then min t m else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, if_true]; exact sum_fin_lt m t
  · simp [hP]

theorem cntI_zero_f0 (k j : ℕ) (hj2 : 2 ≤ j) :
    cntI k j (Sum.inl 0) = 1 + ∑ m ∈ range (k - 1), f0 k j m := by
  unfold cntI
  rw [sum_items]
  have h0 : (if kap k j (Sum.inl ()) = Sum.inl 0 then 1 else 0 : ℕ) = 1 := by simp [kap]
  rw [h0, ← Fin.sum_univ_eq_sum_range (f0 k j)]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [ind0_p, ind0_q, f0]
  by_cases h1 : g.val + 2 < j
  · simp [h1]
  · simp only [h1, if_false, sum_const_zero, add_zero, sum_ind_lt_t]

theorem blk_bound (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    1 + ∑ i ∈ range m, blockSize k (i + 2) ≤ (2 ^ k) ^ (m + 1) / 2 := by
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [sum_range_succ]
    have hb : blockSize k (m + 2) = 3 * (2 ^ k) ^ (m + 1) / 2 := by
      simp [blockSize]
    rw [hb]
    have hx : (2 ^ k) ^ (m + 1 + 1) = (2 ^ k) ^ (m + 1) * 2 ^ k := pow_succ _ _
    have hle : (2 ^ k) ^ (m + 1) * 4 ≤ (2 ^ k) ^ (m + 1) * 2 ^ k := Nat.mul_le_mul_left _ h4
    omega

theorem sum_Ico_block (k j : ℕ) (hj2 : 2 ≤ j) :
    ∑ i ∈ Ico 1 j, blockSize k i = 1 + ∑ m ∈ range (j - 2), blockSize k (m + 2) := by
  rw [Finset.sum_Ico_eq_sum_range, show j - 1 = j - 2 + 1 by omega, sum_range_succ']
  simp only [blockSize, if_true, add_zero, show ∀ m, ¬ (1 + (m + 1) = 1) by intro m; omega,
    if_false, show ∀ m, ¬ (m + 2 = 1) by intro m; omega]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro m _; congr 3; omega

theorem cntI_zero (k j : ℕ) (hk : 2 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    cntI k j (Sum.inl 0) = (2 ^ k) ^ (j - 1) / 2 := by
  rw [cntI_zero_f0 k j hj2]
  have hsplit : ∑ m ∈ range (k - 1), f0 k j m = ∑ m ∈ range (j - 1), f0 k j m := by
    rw [← Finset.sum_range_add_sum_Ico _ (show j - 1 ≤ k - 1 by omega)]
    rw [Finset.sum_eq_zero (s := Ico (j - 1) (k - 1)), add_zero]
    intro m hm
    rw [Finset.mem_Ico] at hm
    simp [f0, show ¬ (m + 2 < j) by omega, show m + 2 ≠ j by omega]
  rw [hsplit, show range (j - 1) = range (j - 2 + 1) by congr 1; omega, sum_range_succ]
  have hlow : ∑ m ∈ range (j - 2), f0 k j m = ∑ m ∈ range (j - 2), blockSize k (m + 2) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    simp only [f0, show m + 2 < j by omega, if_true, blockSize, show m + 2 ≠ 1 by omega, if_false,
      show m + 2 - 1 = m + 1 by omega]
    have := even_pow k (m + 1) (by omega) (by omega)
    omega
  have htop : f0 k j (j - 2) = tSize k j := by
    rw [f0, if_neg (by omega), if_pos (by omega)]
    unfold tSize
    rw [show j - 2 + 1 = j - 1 by omega]
    omega
  rw [hlow, htop]
  have hb := blk_bound k hk (j - 2)
  rw [show j - 2 + 1 = j - 1 by omega] at hb
  unfold tSize
  rw [sum_Ico_block k j hj2]
  omega

theorem cntS_zero' (k : ℕ) [NeZero k] : cntS k 1 (Sum.inl 0) = 1 := by
  unfold cntS
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [sum_agents, Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
  · simp only [ss, agentGroup, if_true, Fin.isValue]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact pow_zero _
  · intro g _ hg
    simp [ss, agentGroup]
    intro h; apply hg; apply Fin.ext; rw [h]; simp
  · simp

theorem nw_sum (k : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ range m, ((2 : ℝ) ^ k) ^ i * weight k (i + 1) = 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [weight]
    · rw [sum_range_succ, ih h]
      simp only [weight, show m + 1 ≠ 1 by omega, if_false, show m + 1 - 2 = m - 1 by omega,
        show m + 1 - 1 = m by omega]
      have : ((2 : ℝ) ^ k) ^ m ≠ 0 := by positivity
      field_simp
      rw [show m = m - 1 + 1 by omega, pow_succ]
      simp only [show m - 1 + 1 - 1 = m - 1 by omega]
      ring

theorem cntS_zero_sum (k j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    cntS k j (Sum.inl 0) = ∑ m ∈ range (j - 1), (2 ^ k) ^ m * slotB k j (m + 1) := by
  unfold cntS
  rw [sum_agents]
  have hj1 : j ≠ 1 := by omega
  have hss : ∀ (g : Fin k) (i : Fin ((2 ^ k) ^ g.val)), ss k j (Sum.inl 0) ⟨g, i⟩ =
      if g.val + 1 < j then slotB k j (g.val + 1) else 0 := by
    intro g i; simp [ss, agentGroup, hj1]; split_ifs with h <;> simp [h]
  simp only [hss, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun m => (2 ^ k) ^ m * if m + 1 < j then slotB k j (m + 1) else 0) k]
  rw [← Finset.sum_range_add_sum_Ico _ (show j - 1 ≤ k by omega)]
  rw [Finset.sum_eq_zero (s := Ico (j - 1) k), add_zero]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [if_pos (by omega)]
  · intro m hm
    rw [Finset.mem_Ico] at hm
    rw [if_neg (by omega), mul_zero]

theorem cntS_zero (k j : ℕ) (hk : 2 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    cntS k j (Sum.inl 0) = (2 ^ k) ^ (j - 1) / 2 := by
  rw [cntS_zero_sum k j hj2 hjk]
  apply Nat.cast_injective (R := ℝ)
  have hdvd : 2 ∣ (2 ^ k) ^ (j - 1) := Nat.dvd_of_mod_eq_zero (even_pow k (j - 1) (by omega) (by omega))
  rw [Nat.cast_div_charZero hdvd]
  have hw : (2 : ℝ) * weight k j ≠ 0 := by
    unfold weight; rw [if_neg (by omega)]; positivity
  apply mul_right_cancel₀ hw
  push_cast
  rw [Finset.sum_mul]
  have h1 : ∀ m ∈ range (j - 1), ((2 : ℝ) ^ k) ^ m * (slotB k j (m + 1) : ℝ) * (2 * weight k j) =
      ((2 : ℝ) ^ k) ^ m * weight k (m + 1) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [mul_assoc, slotB_mul k j (m + 1) hk (by omega) (by omega)]
  rw [Finset.sum_congr rfl h1, nw_sum k (j - 1) (by omega)]
  unfold weight
  rw [if_neg (by omega)]
  have : ((2 : ℝ) ^ k) ^ (j - 1) ≠ 0 := by positivity
  field_simp
  rw [show j - 1 - 1 = j - 2 by omega]

end L2

end ChoresWMMS





namespace ChoresWMMS

open Finset

/-- Multi-class slot packing: items of class `c` cost at most `u c`; if every class has at most
as many items as slots, some assignment gives every bin `b` total cost at most
`∑_c s c b · u c`. -/
theorem packing {X N C : Type} [Fintype X] [Fintype N] [Fintype C] [DecidableEq N]
    [DecidableEq C] (κ : X → C) (v : X → ℝ) (u : C → ℝ) (hu : ∀ c, 0 ≤ u c)
    (hv : ∀ x, v x ≤ u (κ x)) (s : C → N → ℕ)
    (hcount : ∀ c, Fintype.card {x // κ x = c} ≤ ∑ b, s c b) :
    ∃ P : X → N, ∀ b, ∑ x ∈ univ.filter (fun x => P x = b), v x ≤ ∑ c, (s c b : ℝ) * u c := by
  classical
  have hemb : ∀ c, Nonempty ({x // κ x = c} ↪ (Σ b : N, Fin (s c b))) := by
    intro c
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_sigma]
    simpa using hcount c
  let ι : ∀ c, {x // κ x = c} ↪ (Σ b : N, Fin (s c b)) := fun c => (hemb c).some
  let P : X → N := fun x => (ι (κ x) ⟨x, rfl⟩).1
  refine ⟨P, fun b => ?_⟩
  calc ∑ x ∈ univ.filter (fun x => P x = b), v x
      ≤ ∑ x ∈ univ.filter (fun x => P x = b), u (κ x) := Finset.sum_le_sum (fun x _ => hv x)
    _ = ∑ c, ∑ x ∈ (univ.filter (fun x => P x = b)).filter (fun x => κ x = c), u c := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.mem_filter] at hx
        rw [hx.2]
    _ ≤ ∑ c, (s c b : ℝ) * u c := by
        apply Finset.sum_le_sum
        intro c _
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hu c)
        exact_mod_cast (by
          -- injectivity of `ι c` on the fibre
          let S : Finset {x // κ x = c} := univ.filter (fun y => (ι c y).1 = b)
          have h1 : ((univ.filter (fun x => P x = b)).filter (fun x => κ x = c)).card = S.card := by
            apply Finset.card_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : {x // κ x = c}))
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              have := hx.1
              simp only [P] at this
              have e : κ x = c := hx.2
              subst e
              exact this
            · intro x hx y hy hxy
              simpa using hxy
            · intro y hy
              refine ⟨y.1, ?_, rfl⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, y.2⟩
              simp only [P]
              obtain ⟨y, hy'⟩ := y
              subst hy'
              exact hy
          have h2 : S.card ≤ (univ.filter (fun z : Σ b : N, Fin (s c b) => z.1 = b)).card := by
            apply Finset.card_le_card_of_injOn (fun y => ι c y)
            · intro y hy
              simp only [S, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hy
              simp [hy]
            · intro y _ z _ h
              exact (ι c).injective h
          have h3 : (univ.filter (fun z : Σ b : N, Fin (s c b) => z.1 = b)).card = s c b := by
            have : (univ.filter (fun z : Σ b : N, Fin (s c b) => z.1 = b)) =
                (univ : Finset (Fin (s c b))).map (Function.Embedding.sigmaMk b) := by
              ext ⟨b', i⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.sigmaMk_apply]
              constructor
              · rintro rfl; exact ⟨i, rfl⟩
              · rintro ⟨j, hj⟩; cases hj; rfl
            rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          omega : ((univ.filter (fun x => P x = b)).filter (fun x => κ x = c)).card ≤ s c b)

end ChoresWMMS





namespace ChoresWMMS

open Finset

section Generic

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem wmms_le_of (I : Instance N M) (i : N) (hw : 0 ≤ I.w i) (A : M → N) :
    WMMS I i ≤ I.w i * unfairness I i A := by
  unfold WMMS
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ A)) hw

theorem le_wmms_of (I : Instance N M) (i : N) (hw : 0 ≤ I.w i) (c : ℝ)
    (h : ∀ A : M → N, c ≤ unfairness I i A) : I.w i * c ≤ WMMS I i := by
  unfold WMMS
  exact mul_le_mul_of_nonneg_left (Finset.le_inf' _ _ (fun A _ => h A)) hw

theorem unfairness_le (I : Instance N M) (i : N) (A : M → N) (c : ℝ)
    (h : ∀ j, I.cost i (bundle A j) / I.w j ≤ c) : unfairness I i A ≤ c :=
  Finset.sup'_le _ _ (fun j _ => h j)

theorem prop_le_unfairness (I : Instance N M) (hw : ∀ j, 0 < I.w j) (i : N) (A : M → N) :
    I.cost i univ ≤ unfairness I i A * ∑ j, I.w j := by
  have hsplit : I.cost i univ = ∑ j, I.cost i (bundle A j) := by
    unfold Instance.cost bundle
    rw [Finset.sum_fiberwise_of_maps_to (g := A) (fun _ _ => Finset.mem_univ _)]
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j)
  have : I.cost i (bundle A j) / I.w j ≤ unfairness I i A := h
  rwa [div_le_iff₀ (hw j)] at this

end Generic

theorem total_eq {X N C : Type} [Fintype X] [Fintype N] [Fintype C] [DecidableEq C]
    (κ : X → C) (u : C → ℝ) (s : C → N → ℕ)
    (h : ∀ c, u c ≠ 0 → (∑ x, if κ x = c then 1 else 0 : ℕ) = ∑ b, s c b) :
    ∑ x, u (κ x) = ∑ b, ∑ c, (s c b : ℝ) * u c := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := univ) (fun _ _ => mem_univ _), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul,
    ← Finset.sum_mul]
  by_cases hu : u c = 0
  · simp [hu]
  · congr 1
    rw [card_filter, h c hu]
    push_cast; rfl

namespace L2

open T4

theorem weight_pos (k i : ℕ) : 0 < weight k i := by
  unfold weight; split_ifs <;> positivity

theorem card_kap (k j : ℕ) (c : Cls k) : Fintype.card {x // kap k j x = c} = cntI k j c := by
  rw [Fintype.card_subtype, card_filter]; rfl

theorem counts (k j : ℕ) [NeZero k] (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) (c : Cls k) :
    cntI k j c ≤ cntS k j c ∧ (uu k j c ≠ 0 → cntI k j c = cntS k j c) := by
  rcases c with i | ⟨g, b⟩
  · fin_cases i
    · have : cntI k j (Sum.inl 0) = cntS k j (Sum.inl 0) := by
        by_cases hj : j = 1
        · subst hj; rw [cntI_zero', cntS_zero']
        · rw [cntI_zero k j hk (by omega) hjk, cntS_zero k j hk (by omega) hjk]
      exact ⟨this.le, fun _ => this⟩
    · have : cntI k j (Sum.inl 1) = cntS k j (Sum.inl 1) := by
        rw [cntS_one k j hj1 hjk]
        by_cases hj : j = 1
        · subst hj; rw [cntI_one']; simp
        · rw [cntI_one k j (by omega) hjk, if_pos (by omega)]
      exact ⟨this.le, fun _ => this⟩
    · refine ⟨?_, fun h => by simp [uu] at h⟩
      by_cases hj : j = 1
      · subst hj; simp [cntI_two']
      · show cntI k j (Sum.inl 2) ≤ cntS k j (Sum.inl 2)
        rw [cntS_two k j (by omega) hjk]; exact cntI_two_le k j (by omega) hjk
  · have : cntI k j (Sum.inr (g, b)) = cntS k j (Sum.inr (g, b)) := by
      rw [cntI_blk, cntS_blk k j (by omega)]
    exact ⟨this.le, fun _ => this⟩

theorem uu_nonneg (k j : ℕ) (c : Cls k) : 0 ≤ uu k j c := by
  have := weight_pos k j
  rcases c with i | ⟨g, b⟩
  · simp only [uu]; split_ifs <;> first | positivity | linarith
  · have := weight_pos k (g.val + 2)
    simp only [uu]; split_ifs <;> positivity

theorem total_cost (k j : ℕ) [NeZero k] (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∑ x, cost k j x = ∑ b : T4Agent k, weight k (agentGroup b) := by
  simp only [cost_eq_uu]
  rw [total_eq (kap k j) (uu k j) (ss k j) (fun c hc => (counts k j hk hj1 hjk c).2 hc)]
  apply Finset.sum_congr rfl
  intro b _
  exact cap_eq k j hk hj1 hjk b

end L2

open T4 L2 in
theorem lemma_2_core (k : ℕ) [NeZero k] (hk : 2 ≤ k) (a : T4Agent k) :
    WMMS (thm4Instance k) a = (thm4Instance k).w a := by
  obtain ⟨hj1, hjk⟩ := agentGroup_le k a
  set j := agentGroup a with hj
  have hwpos : ∀ b, 0 < (thm4Instance k).w b := fun b => weight_pos k _
  have hva : ∀ x, (thm4Instance k).v a x = cost k j x := fun x => rfl
  apply le_antisymm
  · -- upper bound: a packing whose every bundle costs agent `a` at most its owner's weight
    obtain ⟨P, hP⟩ := packing (kap k j) (cost k j) (uu k j) (uu_nonneg k j)
      (fun x => (cost_eq_uu k j x).le) (ss k j)
      (fun c => by rw [card_kap]; exact (counts k j hk hj1 hjk c).1)
    calc WMMS (thm4Instance k) a ≤ (thm4Instance k).w a * unfairness (thm4Instance k) a P :=
          wmms_le_of _ _ (hwpos a).le P
      _ ≤ (thm4Instance k).w a * 1 := by
          apply mul_le_mul_of_nonneg_left _ (hwpos a).le
          apply unfairness_le
          intro b
          rw [div_le_one (hwpos b)]
          have := hP b
          rw [cap_eq k j hk hj1 hjk b] at this
          exact this
      _ = _ := mul_one _
  · have h := le_wmms_of (thm4Instance k) a (hwpos a).le 1 (fun A => by
      have hp := prop_le_unfairness (thm4Instance k) hwpos a A
      have htot : (thm4Instance k).cost a univ = ∑ b, (thm4Instance k).w b := by
        unfold Instance.cost
        exact total_cost k j hk hj1 hjk
      rw [htot] at hp
      have hS : 0 < ∑ b, (thm4Instance k).w b := Finset.sum_pos (fun b _ => hwpos b) univ_nonempty
      nlinarith)
    simpa using h

end ChoresWMMS


open ChoresWMMS

theorem solution (k : ℕ) [NeZero k] (hk : 2 ≤ k) (a : T4Agent k) :
    (thm4Instance k).cost a Finset.univ = ∑ b, (thm4Instance k).w b ∧
    WMMS (thm4Instance k) a =
      (thm4Instance k).w a * (thm4Instance k).cost a Finset.univ / ∑ b, (thm4Instance k).w b := by
  obtain ⟨hj1, hjk⟩ := L2.agentGroup_le k a
  have htot : (thm4Instance k).cost a Finset.univ = ∑ b, (thm4Instance k).w b := by
    unfold Instance.cost
    exact L2.total_cost k (T4.agentGroup a) hk hj1 hjk
  refine ⟨htot, ?_⟩
  have hS : 0 < ∑ b, (thm4Instance k).w b :=
    Finset.sum_pos (fun b _ => L2.weight_pos k _) Finset.univ_nonempty
  rw [htot, mul_div_assoc, div_self hS.ne', mul_one]
  exact lemma_2_core k hk a
