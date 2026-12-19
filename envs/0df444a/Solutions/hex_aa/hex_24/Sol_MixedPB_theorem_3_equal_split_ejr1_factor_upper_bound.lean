-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr1_factor_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:53:19.954474+00:00
-- url     : https://prove2.me/submissions/b288c092-83e8-4eb4-8761-2b4a46593d20

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_6d.hex_8e.Def_MixedPB_Prop8Data

set_option autoImplicit false

noncomputable section

namespace MixedPB

/-! Generic MES facts under cost utility. -/
namespace MESGen

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem rate_lb (I : Instance n P) (s : MESState n P) (q : P) (σ : ℝ)
    (h : MESRate I I.cost s q σ) : 1 / ((supporters I q).card : ℝ) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  have hc := I.cost_pos q
  have hN : (0 : ℝ) < (supporters I q).card := by exact_mod_cast Finset.card_pos.2 (I.support_nonempty q)
  have : I.cost q ≤ (supporters I q).card * (σ * I.cost q) := by
    calc I.cost q = ∑ i ∈ supporters I q, min (s.remaining i) (σ * I.cost q) := hsum.symm
      _ ≤ ∑ i ∈ supporters I q, σ * I.cost q := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hN]
  nlinarith

theorem least_equal (I : Instance n P) (s : MESState n P) (p : P)
    (h : ∀ i ∈ supporters I p, I.cost p / (supporters I p).card ≤ s.remaining i) :
    IsLeastMESRate I I.cost s p (1 / (supporters I p).card) := by
  have hN : (0 : ℝ) < (supporters I p).card := by exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
  refine ⟨⟨by positivity, ?_⟩, fun q hq => rate_lb I s p q hq⟩
  have hm : ∀ i ∈ supporters I p, min (s.remaining i) (1 / ((supporters I p).card : ℝ) * I.cost p)
      = I.cost p / (supporters I p).card := fun i hi => by
    rw [show 1 / ((supporters I p).card : ℝ) * I.cost p = I.cost p / (supporters I p).card by ring]
    exact min_eq_right (h i hi)
  rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem funds_ge (I : Instance n P) (s : MESState n P) (p : P)
    (h : ∀ i ∈ supporters I p, I.cost p / (supporters I p).card ≤ s.remaining i) :
    I.cost p ≤ SupporterFunds I s p := by
  have hN : (0 : ℝ) < (supporters I p).card := by exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
  calc I.cost p = ∑ _i ∈ supporters I p, I.cost p / (supporters I p).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    _ ≤ _ := Finset.sum_le_sum h

theorem selects_equal (I : Instance n P) (s : MESState n P) (p : P) (hp : p ∉ s.chosen)
    (h : ∀ i ∈ supporters I p, I.cost p / (supporters I p).card ≤ s.remaining i)
    (hmax : ∀ q, MESPurchasable I s q → (supporters I q).card ≤ (supporters I p).card) :
    MESSelects I I.cost s p (1 / (supporters I p).card) := by
  refine ⟨⟨hp, funds_ge I s p h⟩, least_equal I s p h, fun q σ hq hσ => ?_⟩
  have h1 := rate_lb I s q σ hσ.1
  have hq0 : (0 : ℝ) < (supporters I q).card := by exact_mod_cast Finset.card_pos.2 (I.support_nonempty q)
  have h2 : ((supporters I q).card : ℝ) ≤ (supporters I p).card := by exact_mod_cast hmax q hq
  calc 1 / ((supporters I p).card : ℝ) ≤ 1 / (supporters I q).card :=
        one_div_le_one_div_of_le hq0 h2
    _ ≤ σ := h1

theorem next_rem_supp (I : Instance n P) (s : MESState n P) (p : P) (i : Fin n)
    (hi : i ∈ supporters I p) (h : I.cost p / (supporters I p).card ≤ s.remaining i) :
    (mesNext I I.cost s p (1 / (supporters I p).card)).remaining i
      = s.remaining i - I.cost p / (supporters I p).card := by
  simp only [mesNext, if_pos hi]
  rw [min_eq_right (by rw [one_div_mul_eq_div]; exact h), one_div_mul_eq_div]

theorem next_rem_not (I : Instance n P) (s : MESState n P) (p : P) (ρ : ℝ) (i : Fin n)
    (hi : i ∉ supporters I p) : (mesNext I I.cost s p ρ).remaining i = s.remaining i := by
  simp only [mesNext, if_neg hi]

end MESGen

namespace MSProp8

attribute [local instance] Classical.propDecidable

theorem app_large (i : Fin 100) : Prop8Project.large ∈ prop8Approvals i ↔ 89 ≤ i.val := by
  unfold prop8Approvals; rw [Finset.mem_filter]; simp
theorem app_singleton (i : Fin 100) (j : Fin 10) :
    Prop8Project.singleton j ∈ prop8Approvals i ↔ i.val = j.val := by
  unfold prop8Approvals; rw [Finset.mem_filter]; simp
theorem app_shared (i : Fin 100) : Prop8Project.shared ∈ prop8Approvals i ↔ i.val < 10 := by
  unfold prop8Approvals; rw [Finset.mem_filter]; simp
theorem app_missed (i : Fin 100) (j : Fin 3) : Prop8Project.missed j ∈ prop8Approvals i ↔ i.val < 9 := by
  unfold prop8Approvals; rw [Finset.mem_filter]; simp
theorem app_block (i : Fin 100) (j : Fin 20) : Prop8Project.block j ∈ prop8Approvals i ↔
    ((j.val < 19 ∧ 4 * j.val + 10 ≤ i.val ∧ i.val ≤ 4 * j.val + 13) ∨
      (j.val = 19 ∧ (i.val = 9 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88))) := by
  unfold prop8Approvals; rw [Finset.mem_filter]
  by_cases hj : j.val < 19
  · simp [hj]; intro h; omega
  · have : j.val = 19 := by omega
    simp [hj, this]

def V : Prop8Project → Finset (Fin 100)
  | .large => Finset.univ.filter fun i => 89 ≤ i.val
  | .singleton j => Finset.univ.filter fun i => i.val = j.val
  | .shared => Finset.univ.filter fun i => i.val < 10
  | .missed _ => Finset.univ.filter fun i => i.val < 9
  | .block j => Finset.univ.filter fun i =>
      (j.val < 19 ∧ 4 * j.val + 10 ≤ i.val ∧ i.val ≤ 4 * j.val + 13) ∨
      (j.val = 19 ∧ (i.val = 9 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88))

def sz : Prop8Project → ℕ
  | .large => 11
  | .singleton _ => 1
  | .shared => 10
  | .missed _ => 9
  | .block _ => 4

theorem card_V (p : Prop8Project) : (V p).card = sz p := by
  cases p with
  | large => decide
  | singleton j => revert j; decide
  | shared => decide
  | missed j => revert j; decide
  | block j => revert j; decide

theorem mem_V (p : Prop8Project) (i : Fin 100) : i ∈ V p ↔ p ∈ prop8Approvals i := by
  cases p with
  | large => rw [app_large]; simp [V]
  | singleton j => rw [app_singleton]; simp [V]
  | shared => rw [app_shared]; simp [V]
  | missed j => rw [app_missed]; simp [V]
  | block j => rw [app_block]; simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]

theorem cost_pos (p : Prop8Project) : 0 < prop8Cost p := by
  cases p with
  | block j => simp only [prop8Cost]; split_ifs <;> norm_num
  | _ => simp [prop8Cost] <;> norm_num

def I8 : Instance 100 Prop8Project where
  budget := 100
  approvals := prop8Approvals
  cost := prop8Cost
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := cost_pos
  support_nonempty := fun p => by
    have h : (Finset.univ.filter fun i => p ∈ prop8Approvals i) = V p := by
      ext i; rw [Finset.mem_filter, mem_V]; simp
    rw [h, ← Finset.card_pos, card_V]; cases p <;> simp [sz]

theorem supp (p : Prop8Project) : supporters I8 p = V p := by
  ext i; rw [supporters, Finset.mem_filter, mem_V]; simp; rfl

theorem card_supp (p : Prop8Project) : (supporters I8 p).card = sz p := by
  rw [supp, card_V]

theorem c_large : I8.cost .large = 243 / 5 := rfl
theorem c_singleton (j : Fin 10) : I8.cost (.singleton j) = 7 / 50 := rfl
theorem c_shared : I8.cost .shared = 57 / 20 := rfl
theorem c_missed (j : Fin 3) : I8.cost (.missed j) = 3 / 2 := rfl
theorem c_block (j : Fin 20) (hj : j.val < 19) : I8.cost (.block j) = 231 / 100 := by
  have : I8.cost (.block j) = prop8Cost (.block j) := rfl
  rw [this]; simp [prop8Cost, hj]
theorem c_block19 : I8.cost (.block 19) = 47 / 25 := by
  have : I8.cost (.block 19) = prop8Cost (.block 19) := rfl
  rw [this]; simp [prop8Cost]

/-- Sums of functions of `i.val` that are constant on `[0,10)`, `[10,89)`, `[89,100)`. -/
theorem sum3 (f : ℕ → ℝ) (c1 c2 c3 : ℝ) (h1 : ∀ i, i < 10 → f i = c1)
    (h2 : ∀ i, 10 ≤ i → i < 89 → f i = c2) (h3 : ∀ i, 89 ≤ i → i < 100 → f i = c3) :
    ∑ i : Fin 100, f i.val = 10 * c1 + 79 * c2 + 11 * c3 := by
  rw [Fin.sum_univ_eq_sum_range f 100, show 100 = 10 + (79 + 11) by rfl,
    Finset.sum_range_add, Finset.sum_range_add]
  rw [Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.1 hi),
    Finset.sum_congr rfl fun i hi => h2 (10 + i) (by omega) (by have := Finset.mem_range.1 hi; omega),
    Finset.sum_congr rfl fun i hi => h3 (10 + (79 + i)) (by omega) (by have := Finset.mem_range.1 hi; omega)]
  simp; ring

/-! Greedy. -/

def G (m : ℕ) : Finset Prop8Project :=
  Finset.univ.filter fun p => match p with
    | .large => True
    | .singleton j => j.val < m
    | _ => False

theorem mem_G (m : ℕ) (p : Prop8Project) : p ∈ G m ↔
    (p = .large ∨ ∃ j : Fin 10, j.val < m ∧ p = .singleton j) := by
  unfold G; rw [Finset.mem_filter]; cases p <;> simp

theorem costSet_G (m : ℕ) (hm : m ≤ 10) : costSet I8 (G m) = 243 / 5 + m * (7 / 50) := by
  have : G m = insert .large ((Finset.univ.filter fun j : Fin 10 => j.val < m).image .singleton) := by
    ext p; rw [mem_G, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩); · exact Or.inl h
      · exact Or.inr ⟨j, by simp [hj], rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩); · exact Or.inl h
      · exact Or.inr ⟨j, by simpa using hj, rfl⟩
  rw [this, costSet, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => by injection h)]
  rw [Finset.sum_congr rfl fun j _ => c_singleton j, Finset.sum_const, nsmul_eq_mul, c_large]
  have hc : (Finset.univ.filter fun j : Fin 10 => j.val < m).card = m := by
    interval_cases m <;> decide
  rw [hc]

theorem G10 : G 10 = prop8GreedyOut := by
  ext p; unfold G prop8GreedyOut; rw [Finset.mem_filter, Finset.mem_filter]
  cases p <;> simp

theorem greedy_tail (m : ℕ) (hm : m ≤ 10) : GreedyRun I8 50 .standard (G m) (G 10) := by
  induction h : 10 - m generalizing m with
  | zero =>
    have : m = 10 := by omega
    subst this
    refine GreedyRun.stop _ fun p hp => ?_
    rw [costSet_G 10 le_rfl]
    have := I8.cost_pos p
    push_cast; linarith
  | succ d ih =>
    have hm' : m < 10 := by omega
    have hins : insert (Prop8Project.singleton ⟨m, hm'⟩) (G m) = G (m + 1) := by
      ext p; rw [Finset.mem_insert, mem_G, mem_G]
      constructor
      · rintro (rfl | h | ⟨j, hj, rfl⟩)
        · exact Or.inr ⟨_, by simp, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, rfl⟩
      · rintro (h | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inl h)
        · by_cases hjm : j.val < m
          · exact Or.inr (Or.inr ⟨j, hjm, rfl⟩)
          · left; congr 1; ext; simp; omega
    refine GreedyRun.step_standard _ _ (.singleton ⟨m, hm'⟩) rfl ⟨⟨?_, ?_⟩, ?_⟩ ?_
    · rw [mem_G]; rintro (h | ⟨j, hj, h⟩)
      · cases h
      · injection h with h; rw [← h] at hj; simp at hj
    · rw [costSet_G m hm, c_singleton]
      have : (m : ℝ) ≤ 9 := by exact_mod_cast (by omega : m ≤ 9)
      linarith
    · rintro q ⟨hq, hqc⟩
      rw [card_supp, card_supp]
      rw [costSet_G m hm] at hqc
      have : (m : ℝ) * (7 / 50) ≥ 0 := by positivity
      cases q with
      | singleton j => exact le_rfl
      | large => exact absurd ((mem_G m _).2 (Or.inl rfl)) hq
      | shared => rw [c_shared] at hqc; linarith
      | missed j => rw [c_missed] at hqc; linarith
      | block j =>
        by_cases hj : j.val < 19
        · rw [c_block j hj] at hqc; linarith
        · have : j = 19 := by ext; simp; omega
          subst this; rw [c_block19] at hqc; linarith
    · rw [hins]; exact ih (m + 1) (by omega) (by omega)

theorem greedy : IsGreedyOutcome I8 .standard 50 ∅ prop8GreedyOut := by
  rw [← G10]
  refine GreedyRun.step_standard _ _ .large rfl ⟨⟨by simp, ?_⟩, ?_⟩ ?_
  · simp [costSet, c_large]; norm_num
  · rintro q -
    rw [card_supp, card_supp]; cases q <;> simp [sz]
  · have : insert Prop8Project.large (∅ : Finset Prop8Project) = G 0 := by
      ext p; rw [mem_G]; simp
    rw [this]; exact greedy_tail 0 (by norm_num)

/-! Equal-Split payments and budgets. -/

def πN (i : ℕ) : ℝ := if i < 10 then 7 / 50 else if i < 89 then 0 else 243 / 55
def bN (i : ℕ) : ℝ := if i < 10 then 1947 / 4450 else if i < 89 then 257 / 445 else 0
def π8 : Fin 100 → ℝ := fun i => πN i.val
def b8 : Fin 100 → ℝ := fun i => bN i.val

theorem G_inter (i : Fin 100) : prop8GreedyOut ∩ I8.approvals i =
    if h : i.val < 10 then {Prop8Project.singleton ⟨i.val, h⟩}
    else if 89 ≤ i.val then {Prop8Project.large} else ∅ := by
  rw [← G10]
  ext p; rw [Finset.mem_inter, mem_G]; show _ ∧ p ∈ prop8Approvals i ↔ _
  split_ifs with h1 h2
  · rw [Finset.mem_singleton]; constructor
    · rintro ⟨rfl | ⟨j, -, rfl⟩, hp⟩
      · rw [app_large] at hp; omega
      · rw [app_singleton] at hp; congr 1; ext; exact hp.symm
    · rintro rfl; exact ⟨Or.inr ⟨_, h1, rfl⟩, by rw [app_singleton]⟩
  · rw [Finset.mem_singleton]; constructor
    · rintro ⟨rfl | ⟨j, -, rfl⟩, hp⟩
      · rfl
      · rw [app_singleton] at hp; omega
    · rintro rfl; exact ⟨Or.inl rfl, by rw [app_large]; exact h2⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨rfl | ⟨j, -, rfl⟩, hp⟩
    · rw [app_large] at hp; omega
    · rw [app_singleton] at hp; omega

theorem equalSplit : IsEqualSplitPayment I8 prop8GreedyOut π8 := by
  funext i
  unfold equalSplitPayment π8 πN
  rw [G_inter]
  split_ifs <;> first
    | omega
    | (rw [Finset.sum_singleton, card_supp, c_singleton]; simp [sz]; done)
    | (rw [Finset.sum_singleton, card_supp, c_large]; simp [sz]; norm_num; done)
    | simp

theorem costSet_GO : costSet I8 prop8GreedyOut = 50 := by
  rw [← G10, costSet_G 10 le_rfl]; norm_num

theorem rebal : IsRebalanced I8 (1 / 2) π8 b8 := by
  refine ⟨⟨fun i => ?_, ?_⟩, 257 / 445, ⟨fun i => ?_, ⟨0, ?_⟩⟩, ?_⟩
  · unfold b8 bN; split_ifs <;> norm_num
  · show ∑ i : Fin 100, bN i.val = _
    rw [sum3 bN (1947 / 4450) (257 / 445) 0 (fun i h => by simp [bN, h])
      (fun i h1 h2 => by simp [bN, h2, show ¬ i < 10 by omega])
      (fun i h1 h2 => by simp [bN, show ¬ i < 10 by omega, show ¬ i < 89 by omega])]
    show _ = 1 / 2 * (100 : ℝ); norm_num
  · unfold π8 b8 πN bN; split_ifs <;> norm_num
  · simp [π8, b8, πN, bN]; norm_num
  · rintro b' L' ⟨hb0, hbs⟩ ⟨hL, -⟩
    -- sum over the 89 low voters
    have h1 : ∑ i : Fin 100, (if i.val < 89 then L' else 0) ≤
        ∑ i : Fin 100, (if i.val < 89 then π8 i + b' i else 0) :=
      Finset.sum_le_sum fun i _ => by split_ifs; exacts [hL i, le_rfl]
    have h2 : ∑ i : Fin 100, (if i.val < 89 then π8 i + b' i else 0) ≤
        ∑ i : Fin 100, ((if i.val < 89 then π8 i else 0) + b' i) :=
      Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hb0 i]
    rw [Finset.sum_add_distrib, hbs] at h2
    have h3 : ∑ i : Fin 100, (if i.val < 89 then π8 i else 0) = 7 / 5 := by
      show ∑ i : Fin 100, (fun i : ℕ => if i < 89 then πN i else 0) i.val = _
      rw [sum3 (fun i => if i < 89 then πN i else 0) (7 / 50) 0 0
        (fun i h => by simp [πN, h, show i < 89 by omega])
        (fun i h1 h2 => by simp [πN, h2, show ¬ i < 10 by omega])
        (fun i h1 h2 => by simp [show ¬ i < 89 by omega])]
      norm_num
    have h4 : ∑ i : Fin 100, (if i.val < 89 then L' else 0) = 89 * L' := by
      rw [sum3 (fun i => if i < 89 then L' else 0) L' L' 0 (fun i h => by simp [show i < 89 by omega])
        (fun i h1 h2 => by simp [h2]) (fun i h1 h2 => by simp [show ¬ i < 89 by omega])]
      ring
    rw [h3] at h2; rw [h4] at h1
    have : I8.budget = 100 := rfl
    rw [this] at h2
    linarith

theorem profile : IsPreallocationProfile I8 prop8GreedyOut (1 / 2) π8 b8 := by
  refine ⟨by norm_num, ⟨fun i => by unfold π8 πN; split_ifs <;> norm_num, ?_⟩, rebal⟩
  show ∑ i : Fin 100, πN i.val ≤ _
  rw [costSet_GO, sum3 πN (7 / 50) 0 (243 / 55) (fun i h => by simp [πN, h])
    (fun i h1 h2 => by simp [πN, h2, show ¬ i < 10 by omega])
    (fun i h1 h2 => by simp [πN, show ¬ i < 10 by omega, show ¬ i < 89 by omega])]
  norm_num

/-! The MES run. -/

def CM (m : ℕ) : Finset Prop8Project :=
  Finset.univ.filter fun p => match p with
    | .large | .singleton _ | .shared => True
    | .missed _ => False
    | .block j => j.val < m

theorem mem_CM (m : ℕ) (p : Prop8Project) : p ∈ CM m ↔ match p with
    | .large | .singleton _ | .shared => True
    | .missed _ => False
    | .block j => j.val < m := by
  unfold CM; rw [Finset.mem_filter]; simp

def rN (m i : ℕ) : ℝ :=
  if i < 10 then 543 / 3560 else if i < 10 + 4 * m then 257 / 445 - 231 / 400
  else if i < 89 then 257 / 445 else 0

def t (m : ℕ) : MESState 100 Prop8Project := ⟨CM m, fun i => rN m i.val⟩

theorem state_ext {s u : MESState 100 Prop8Project} (h1 : s.chosen = u.chosen)
    (h2 : s.remaining = u.remaining) : s = u := by
  cases s; cases u; simp_all

def s0 : MESState 100 Prop8Project := ⟨prop8GreedyOut, b8⟩

theorem supp_shared_mem (i : Fin 100) : i ∈ supporters I8 .shared ↔ i.val < 10 := by
  rw [supp]; simp [V]

theorem supp_missed_mem (j : Fin 3) (i : Fin 100) : i ∈ supporters I8 (.missed j) ↔ i.val < 9 := by
  rw [supp]; simp [V]

theorem supp_block_mem (j : Fin 20) (i : Fin 100) : i ∈ supporters I8 (.block j) ↔
    ((j.val < 19 ∧ 4 * j.val + 10 ≤ i.val ∧ i.val ≤ 4 * j.val + 13) ∨
      (j.val = 19 ∧ (i.val = 9 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88))) := by
  rw [supp]; simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]

theorem card_shared : ((supporters I8 .shared).card : ℝ) = 10 := by rw [card_supp]; rfl
theorem card_block (j : Fin 20) : ((supporters I8 (.block j)).card : ℝ) = 4 := by rw [card_supp]; rfl

theorem step0_sel : MESSelects I8 I8.cost s0 .shared (1 / ((supporters I8 .shared).card : ℝ)) := by
  apply MESGen.selects_equal
  · show Prop8Project.shared ∉ prop8GreedyOut
    rw [← G10, mem_G]; rintro (h | ⟨j, -, h⟩) <;> cases h
  · intro i hi
    rw [supp_shared_mem] at hi
    rw [card_shared, c_shared]
    show _ ≤ bN i.val
    simp [bN, hi]; norm_num
  · rintro q ⟨hq, -⟩
    rw [card_supp, card_supp]
    cases q with
    | large => exact absurd (by show _ ∈ prop8GreedyOut; rw [← G10, mem_G]; exact Or.inl rfl) hq
    | singleton j => exact absurd (by show _ ∈ prop8GreedyOut; rw [← G10, mem_G]; exact Or.inr ⟨j, j.2, rfl⟩) hq
    | _ => simp [sz]

theorem step0_next : t 0 = mesNext I8 I8.cost s0 .shared (1 / ((supporters I8 .shared).card : ℝ)) := by
  apply state_ext
  · show CM 0 = insert .shared prop8GreedyOut
    ext p; rw [mem_CM, Finset.mem_insert, ← G10, mem_G]
    cases p <;> simp
  · funext i
    by_cases hi : i ∈ supporters I8 .shared
    · rw [MESGen.next_rem_supp _ _ _ _ hi, card_shared, c_shared]
      · have := (supp_shared_mem i).1 hi
        show rN 0 i.val = bN i.val - _
        simp [rN, bN, this]; norm_num
      · have := (supp_shared_mem i).1 hi
        rw [card_shared, c_shared]; show _ ≤ bN i.val; simp [bN, this]; norm_num
    · rw [MESGen.next_rem_not _ _ _ _ _ hi]
      have := hi; rw [supp_shared_mem] at this
      show rN 0 i.val = bN i.val
      simp [rN, bN, this]

theorem funds_missed (m : ℕ) (j : Fin 3) (s : MESState 100 Prop8Project)
    (h : ∀ i : Fin 100, i.val < 9 → s.remaining i = 543 / 3560) :
    SupporterFunds I8 s (.missed j) < I8.cost (.missed j) := by
  unfold SupporterFunds
  rw [Finset.sum_congr rfl fun i hi => h i ((supp_missed_mem j i).1 hi), Finset.sum_const,
    nsmul_eq_mul, card_supp, c_missed]
  simp [sz]; norm_num

theorem stepm_sel (m : ℕ) (hm : m < 19) :
    MESSelects I8 I8.cost (t m) (.block ⟨m, by omega⟩)
      (1 / ((supporters I8 (.block ⟨m, by omega⟩)).card : ℝ)) := by
  apply MESGen.selects_equal
  · show _ ∉ CM m
    rw [mem_CM]; simp
  · intro i hi
    rw [supp_block_mem] at hi
    simp only [hm, true_and] at hi
    rcases hi with hi | ⟨h, -⟩
    · rw [card_block, c_block _ hm]
      show _ ≤ rN m i.val
      simp [rN, show ¬ i.val < 10 by omega, show ¬ i.val < 10 + 4 * m by omega,
        show i.val < 89 by omega]
      norm_num
    · omega
  · rintro q ⟨hq, hf⟩
    rw [card_supp, card_supp]
    cases q with
    | missed j =>
      exact absurd hf (not_le.2 (funds_missed m j (t m) fun i hi => by
        show rN m i.val = _; simp [rN, show i.val < 10 by omega]))
    | large => exact absurd ((mem_CM m _).2 trivial) hq
    | singleton j => exact absurd ((mem_CM m _).2 trivial) hq
    | shared => exact absurd ((mem_CM m _).2 trivial) hq
    | block j => exact le_rfl

theorem stepm_next (m : ℕ) (hm : m < 19) :
    t (m + 1) = mesNext I8 I8.cost (t m) (.block ⟨m, by omega⟩)
      (1 / ((supporters I8 (.block ⟨m, by omega⟩)).card : ℝ)) := by
  apply state_ext
  · show CM (m + 1) = insert _ (CM m)
    ext p; rw [mem_CM, Finset.mem_insert, mem_CM]
    cases p with
    | block j =>
      simp only [Prop8Project.block.injEq, Fin.ext_iff]
      omega
    | _ => simp
  · funext i
    by_cases hi : i ∈ supporters I8 (.block ⟨m, by omega⟩)
    · have hi' := (supp_block_mem _ i).1 hi
      simp only [hm, true_and] at hi'
      rcases hi' with hi' | ⟨h, -⟩
      · rw [MESGen.next_rem_supp _ _ _ _ hi, card_block, c_block _ hm]
        · show rN (m + 1) i.val = rN m i.val - _
          simp [rN, show ¬ i.val < 10 by omega, show ¬ i.val < 10 + 4 * m by omega,
            show i.val < 10 + 4 * (m + 1) by omega, show i.val < 89 by omega]
          norm_num
        · rw [card_block, c_block _ hm]
          show _ ≤ rN m i.val
          simp [rN, show ¬ i.val < 10 by omega, show ¬ i.val < 10 + 4 * m by omega,
            show i.val < 89 by omega]
          norm_num
      · have : m = 19 := h
        omega
    · rw [MESGen.next_rem_not _ _ _ _ _ hi]
      have hi' := hi; rw [supp_block_mem] at hi'
      simp only [hm, true_and] at hi'
      show rN (m + 1) i.val = rN m i.val
      unfold rN
      have : ¬ (4 * m + 10 ≤ i.val ∧ i.val ≤ 4 * m + 13) := fun h => hi' (Or.inl h)
      split_ifs <;> first | rfl | omega

def x19 : ℝ := 30749 / 53400
def ρ19 : ℝ := x19 / (47 / 25)

theorem supp19 : supporters I8 (.block 19) = {⟨9, by norm_num⟩, ⟨86, by norm_num⟩, ⟨87, by norm_num⟩, ⟨88, by norm_num⟩} := by
  rw [supp]; decide

theorem rate19 : MESRate I8 I8.cost (t 19) (.block 19) ρ19 := by
  refine ⟨by unfold ρ19 x19; norm_num, ?_⟩
  rw [c_block19, show ρ19 * (47 / 25) = x19 by unfold ρ19; field_simp, supp19]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [t, rN, x19]
  norm_num

theorem least19 : IsLeastMESRate I8 I8.cost (t 19) (.block 19) ρ19 := by
  refine ⟨rate19, fun σ ⟨hσ0, hσ⟩ => ?_⟩
  by_contra hlt
  push_neg at hlt
  rw [c_block19, supp19] at hσ
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hσ
  simp only [t, rN] at hσ
  norm_num at hσ
  have hx : σ * (47 / 25) < x19 := by
    have := mul_lt_mul_of_pos_right hlt (by norm_num : (0 : ℝ) < 47 / 25)
    rwa [show ρ19 * (47 / 25) = x19 by unfold ρ19; field_simp] at this
  unfold x19 at hx
  have e1 := min_le_left (543 / 3560 : ℝ) (σ * (47 / 25))
  have e2 := min_le_right (257 / 445 : ℝ) (σ * (47 / 25))
  linarith

def u : MESState 100 Prop8Project := mesNext I8 I8.cost (t 19) (.block 19) ρ19

theorem sel19 : MESSelects I8 I8.cost (t 19) (.block 19) ρ19 := by
  refine ⟨⟨?_, ?_⟩, least19, fun q σ hq hσ => ?_⟩
  · show _ ∉ CM 19; rw [mem_CM]; simp
  · unfold SupporterFunds
    rw [c_block19, supp19, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [t, rN]; norm_num
  · obtain ⟨hq, hf⟩ := hq
    cases q with
    | missed j =>
      exact absurd hf (not_le.2 (funds_missed 19 j (t 19) fun i hi => by
        show rN 19 i.val = _; simp [rN, show i.val < 10 by omega]))
    | large => exact absurd ((mem_CM 19 _).2 trivial) hq
    | singleton j => exact absurd ((mem_CM 19 _).2 trivial) hq
    | shared => exact absurd ((mem_CM 19 _).2 trivial) hq
    | block j =>
      have : j = 19 := by
        by_contra hne
        apply hq; show _ ∈ CM 19; rw [mem_CM]; show j.val < 19
        have := j.2; have : j.val ≠ 19 := fun h => hne (Fin.ext h); omega
      subst this
      exact least19.2 σ hσ.1

theorem tail (m : ℕ) (hm : m ≤ 19) : MESRun I8 I8.cost (t m) u := by
  induction h : 19 - m generalizing m with
  | zero =>
    have : m = 19 := by omega
    subst this
    exact MESRun.step _ _ _ _ _ sel19 rfl (MESRun.refl _)
  | succ d ih =>
    have hm' : m < 19 := by omega
    exact MESRun.step (t m) (t (m + 1)) u _ _ (stepm_sel m hm') (stepm_next m hm')
      (ih (m + 1) (by omega) (by omega))

theorem u_chosen : u.chosen = prop8MESOut := by
  show insert _ (CM 19) = _
  ext p; rw [Finset.mem_insert, mem_CM]; unfold prop8MESOut; rw [Finset.mem_filter]
  cases p with
  | block j =>
    simp only [Prop8Project.block.injEq, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      by_cases h : j.val < 19
      · exact Or.inr h
      · left; ext; simp; omega
  | _ => simp

theorem u_low (i : Fin 100) (hi : i.val < 9) : u.remaining i = 543 / 3560 := by
  unfold u
  rw [MESGen.next_rem_not]
  · show rN 19 i.val = _; simp [rN, show i.val < 10 by omega]
  · rw [supp19]; intro h; simp [Fin.ext_iff] at h; omega

theorem mes : IsCostMESOutcome I8 prop8GreedyOut b8 prop8MESOut := by
  refine ⟨u, MESRun.step s0 (t 0) u _ _ step0_sel step0_next (tail 0 (by norm_num)), ?_, u_chosen⟩
  intro p hp
  rw [u_chosen] at hp
  cases p with
  | missed j => exact funds_missed 19 j u u_low
  | _ => exfalso; apply hp; unfold prop8MESOut; rw [Finset.mem_filter]; simp

theorem mem_out (p : Prop8Project) : p ∈ prop8MESOut ↔ ∀ j, p ≠ .missed j := by
  unfold prop8MESOut; rw [Finset.mem_filter]; cases p <;> simp

def N8 : Finset (Fin 100) := Finset.univ.filter fun i => i.val < 9
def T8 : Finset Prop8Project := Finset.univ.image Prop8Project.missed

theorem costSet_missedset (Q : Finset Prop8Project) (hQ : ∀ p ∈ Q, ∃ j, p = .missed j) :
    costSet I8 Q = Q.card * (3 / 2) := by
  unfold costSet
  rw [Finset.sum_congr rfl fun p hp => ?_, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨j, rfl⟩ := hQ p hp
  exact c_missed j

theorem not_ejr1 : ¬ EJRk I8 (1 / 2) 1 prop8MESOut := by
  have hT : ∀ p ∈ T8, ∃ j, p = .missed j := by
    intro p hp; unfold T8 at hp; rw [Finset.mem_image] at hp
    obtain ⟨j, -, rfl⟩ := hp; exact ⟨j, rfl⟩
  have hTcard : T8.card = 3 := by
    unfold T8; rw [Finset.card_image_of_injective _ (fun a b h => by injection h)]; simp
  have hTc : costSet I8 T8 = 9 / 2 := by
    rw [costSet_missedset T8 hT, hTcard]; norm_num
  have hN : N8.card = 9 := by decide
  intro h
  have hcoh : IsCohesive I8 (1 / 2) N8 T8 := by
    refine ⟨⟨⟨0, by norm_num⟩, by unfold N8; simp⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨j, rfl⟩ := hT p hp
      unfold commonApproved; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      unfold N8 at hi; rw [Finset.mem_filter] at hi
      show _ ∈ prop8Approvals i
      rw [app_missed]; exact hi.2
    · rw [hTc, hN]
      have : I8.budget = 100 := rfl
      rw [this]; norm_num
  rcases h N8 T8 hcoh with h1 | ⟨i, hi, Q, hQ, hQk, hlt⟩
  · have : T8 ∩ prop8MESOut = ∅ := by
      ext p; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hp; obtain ⟨j, rfl⟩ := hT p hp
      rw [mem_out]; intro h; exact h j rfl
    rw [this, hTcard] at h1
    simp at h1
  · unfold N8 at hi; rw [Finset.mem_filter] at hi
    have hi9 := hi.2
    have hQm : ∀ p ∈ Q, ∃ j, p = .missed j := by
      intro p hp
      have := hQ hp
      rw [Finset.mem_sdiff, mem_out] at this
      obtain ⟨-, hno⟩ := this
      push_neg at hno
      obtain ⟨j, rfl⟩ := hno
      exact ⟨j, rfl⟩
    have hsat : costSatisfaction I8 i prop8MESOut = 299 / 100 := by
      have : prop8MESOut ∩ I8.approvals i =
          {Prop8Project.singleton ⟨i.val, by omega⟩, Prop8Project.shared} := by
        ext p; rw [Finset.mem_inter, mem_out, Finset.mem_insert, Finset.mem_singleton]
        show _ ∧ p ∈ prop8Approvals i ↔ _
        cases p with
        | large => rw [app_large]; simp; omega
        | singleton j =>
          rw [app_singleton]; simp [Fin.ext_iff, eq_comm]
        | shared => rw [app_shared]; simp; omega
        | missed j => simp
        | block j => rw [app_block]; simp; omega
      rw [costSatisfaction, this, costSet, Finset.sum_insert (by simp), Finset.sum_singleton,
        c_singleton, c_shared]
      norm_num
    rw [hTc, hsat, costSet_missedset Q hQm] at hlt
    have : (Q.card : ℝ) ≤ 1 := by exact_mod_cast hQk
    linarith


theorem minshare : IsMinimumVoterBudgetShare I8 π8 b8 (257 / 445) := by
  refine ⟨257 / 445, ⟨fun i => ?_, ⟨⟨10, by norm_num⟩, ?_⟩⟩, ?_⟩
  · show (257 / 445 : ℝ) ≤ πN i.val + bN i.val
    unfold πN bN
    split_ifs <;> norm_num
  · show πN 10 + bN 10 = 257 / 445
    unfold πN bN; norm_num
  · show (257 / 445 : ℝ) = 257 / 445 * ((100 : ℕ) : ℝ) / 100
    norm_num

end MSProp8

theorem ejr1_imp_ejrk_one {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P) (h : EJR1 I α Pstar) :
    EJRk I α 1 Pstar := by
  intro N' T hcoh
  rcases h N' T hcoh with hT | ⟨i, hi, p, hp, hlt⟩
  · left
    have : T ∩ Pstar = T := Finset.inter_eq_left.2 hT
    rw [this]; omega
  · right
    refine ⟨i, hi, {p}, Finset.singleton_subset_iff.2 hp, by simp, ?_⟩
    simpa [costSet] using hlt

theorem ejr1_mono {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (hα : α ≤ α') (Pstar : Finset P)
    (h : EJR1 I α' Pstar) : EJR1 I α Pstar := by
  intro N' T ⟨hne, hsub, hc⟩
  apply h N' T ⟨hne, hsub, le_trans hc ?_⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hB := I.budget_pos
  apply div_le_div_of_nonneg_right _ hn
  apply mul_le_mul_of_nonneg_right _ hB.le
  exact mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : 445 / 514 ≤ θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (αE * θ) Pstar := by
  intro h
  have h1 := h MSProp8.I8 50 prop8GreedyOut prop8MESOut (1 / 2) (257 / 445) MSProp8.π8 MSProp8.b8
    MSProp8.greedy MSProp8.equalSplit MSProp8.profile MSProp8.minshare MSProp8.mes
  have h2 := ejr1_mono MSProp8.I8 (1 / 2) _ (by nlinarith) _ h1
  exact MSProp8.not_ejr1 (ejr1_imp_ejrk_one _ _ _ h2)
