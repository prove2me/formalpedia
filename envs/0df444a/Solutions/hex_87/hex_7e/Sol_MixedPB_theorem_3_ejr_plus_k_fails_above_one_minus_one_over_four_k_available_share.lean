-- Prove2me | solution 1 for MixedPB.theorem_3_ejr_plus_k_fails_above_one_minus_one_over_four_k_available_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:38:25.108322+00:00
-- url     : https://prove2.me/submissions/deec81b5-fac8-4be8-b087-54383b9ccae3

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace T3KA

/-! Parametric family (`k, t ≥ 1`, `s > 0`), with `m = (2k-1)t+1`.  Voters
`Fin (t + 2m + M)`: the `j`-voters `[0, t)`, members `[t, t+m)`, outsiders `[t+m, t+2m)`, and
`M` idle voters `[t+2m, t+2m+M)` approving nothing.
Projects `Bool ⊕ (Fin t ⊕ Fin k)`: `F = inl true` (cost `(2kt+1)(2k-1)`, approved by the
`j`-voters and the outsiders), `E = inl false` (cost `2km`, approved by the members),
`q_j = inr (inl j)` (cost `1`, approved by `j`), `p_i = inr (inr i)` (cost `t+s`, approved by
the `j`-voters and the members). -/

def mm (k t : ℕ) : ℕ := (2 * k - 1) * t + 1

abbrev Pj (t k : ℕ) := Bool ⊕ (Fin t ⊕ Fin k)

def good (k t : ℕ) (i : ℕ) : Pj t k → Bool
  | .inl true => decide (i < t ∨ (t + mm k t ≤ i ∧ i < t + 2 * mm k t))
  | .inl false => decide (t ≤ i ∧ i < t + mm k t)
  | .inr (.inl j) => decide (i = j.val)
  | .inr (.inr _) => decide (i < t + mm k t)

def appr (k t M : ℕ) (i : Fin (t + 2 * mm k t + M)) : Finset (Pj t k) :=
  Finset.univ.filter fun x => good k t i.val x = true

def cst (k t : ℕ) (s : ℝ) : Pj t k → ℝ
  | .inl true => (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1)
  | .inl false => 2 * (k : ℝ) * ((2 * (k : ℝ) - 1) * t + 1)
  | .inr (.inl _) => 1
  | .inr (.inr _) => (t : ℝ) + s

def bud (k t M : ℕ) : ℝ :=
  (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) + t + (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) - 1) * t + 1)
    + 2 * (k : ℝ) * M

theorem mm_pos (k t : ℕ) : 1 ≤ mm k t := by unfold mm; omega

theorem mm_cast {k : ℕ} (t : ℕ) (hk : 0 < k) : (mm k t : ℝ) = (2 * (k : ℝ) - 1) * t + 1 := by
  unfold mm
  have h : 1 ≤ 2 * k := by omega
  push_cast [Nat.cast_sub h]
  ring

theorem bud_pos {k : ℕ} (t M : ℕ) (hk : 0 < k) : 0 < bud k t M := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold bud
  have h1 : 0 ≤ (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) := by
    apply mul_nonneg <;> nlinarith
  have h2 : 0 < (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) - 1) * t + 1) := by
    apply mul_pos <;> nlinarith
  have h3 : 0 ≤ 2 * (k : ℝ) * M := by positivity
  linarith

def I {k t : ℕ} (M : ℕ) (hk : 0 < k) (ht : 0 < t) (s : ℝ) (hs : 0 < s) :
    Instance (t + 2 * mm k t + M) (Pj t k) where
  budget := bud k t M
  approvals := appr k t M
  cost := cst k t s
  n_pos := by omega
  budget_pos := bud_pos t M hk
  cost_pos := fun p => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    rcases p with b | j | j
    · cases b
      · simp only [cst]; apply mul_pos <;> nlinarith
      · simp only [cst]; apply mul_pos <;> nlinarith
    · simp [cst]
    · simp only [cst]; linarith
  support_nonempty := fun p => by
    have hm := mm_pos k t
    rcases p with b | j | j
    · cases b
      · exact ⟨⟨t, by omega⟩, by simp [appr, good]; omega⟩
      · exact ⟨⟨0, by omega⟩, by simp [appr, good]; omega⟩
    · exact ⟨⟨j.val, by omega⟩, by simp [appr, good]⟩
    · exact ⟨⟨0, by omega⟩, by simp [appr, good]; omega⟩

variable {k t : ℕ} {M : ℕ}

/-! ### Named projects and voter sets. -/

variable (k t M) in
def pF : Pj t k := .inl true
variable (k t M) in
def pE : Pj t k := .inl false
variable (k t M) in
def qEmb : Fin t ↪ Pj t k := ⟨fun j => .inr (.inl j), fun a b h => by simpa using h⟩
variable (k t M) in
def pEmb : Fin k ↪ Pj t k := ⟨fun j => .inr (.inr j), fun a b h => by simpa using h⟩

variable (k t M) in
def pre : Finset (Pj t k) := insert (pF k t) (Finset.univ.map (qEmb k t))
variable (k t M) in
def Qset : Finset (Pj t k) := Finset.univ.map (pEmb k t)
variable (k t M) in
def fin3 : Finset (Pj t k) := insert (pE k t) (pre k t)

variable (k t M) in
def Jset : Finset (Fin (t + 2 * mm k t + M)) := Finset.univ.filter fun i => i.val < t
variable (k t M) in
def Mset : Finset (Fin (t + 2 * mm k t + M)) :=
  Finset.univ.filter fun i => t ≤ i.val ∧ i.val < t + mm k t
variable (k t M) in
def Oset : Finset (Fin (t + 2 * mm k t + M)) :=
  Finset.univ.filter fun i => t + mm k t ≤ i.val ∧ i.val < t + 2 * mm k t
variable (k t M) in
def Gset : Finset (Fin (t + 2 * mm k t + M)) := Finset.univ.filter fun i => i.val < t + mm k t

variable (k t M) in
def BG : ℝ := (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) + t

theorem mem_pre (x : Pj t k) : x ∈ pre k t ↔ x = pF k t ∨ ∃ j : Fin t, x = .inr (.inl j) := by
  simp only [pre, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, qEmb,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (h | ⟨j, rfl⟩); exact Or.inl h; exact Or.inr ⟨j, rfl⟩
  · rintro (h | ⟨j, rfl⟩); exact Or.inl h; exact Or.inr ⟨j, rfl⟩

theorem pF_notin_map : pF k t ∉ Finset.univ.map (qEmb k t) := by
  simp [pF, qEmb]

theorem card_filter_lt (N a : ℕ) (h : a ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < a)).card = a := by
  have : (Finset.univ.filter (fun j : Fin N => j.val < a)).map Fin.valEmbedding =
      Finset.range a := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨b, h1, rfl⟩; exact h1
    · intro h1; exact ⟨⟨x, by omega⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]

theorem card_filter_Ico (N a b : ℕ) (h : b ≤ N) :
    (Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b)).card = b - a := by
  have : (Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b)).map Fin.valEmbedding =
      Finset.Ico a b := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨c, h1, rfl⟩; exact h1
    · intro h1; exact ⟨⟨x, by omega⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

theorem card_J : (Jset k t M).card = t := card_filter_lt _ _ (by omega)
theorem card_M : (Mset k t M).card = mm k t := by
  rw [Mset, card_filter_Ico _ _ _ (by omega)]; omega
theorem card_O : (Oset k t M).card = mm k t := by
  rw [Oset, card_filter_Ico _ _ _ (by omega)]; omega
theorem card_G : (Gset k t M).card = t + mm k t := card_filter_lt _ _ (by omega)
theorem card_Q : (Qset k t).card = k := by simp [Qset]

variable (hk : 0 < k) (ht : 0 < t) {s : ℝ} (hs : 0 < s)

theorem mem_appr (i : Fin (t + 2 * mm k t + M)) (x : Pj t k) :
    x ∈ (I M hk ht s hs).approvals i ↔ good k t i.val x = true := by
  simp [I, appr]

theorem supp_F : supporters (I M hk ht s hs) (pF k t) = Jset k t M ∪ Oset k t M := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, mem_appr, pF,
    good, decide_eq_true_eq, Jset, Oset, Finset.mem_union]
theorem supp_E : supporters (I M hk ht s hs) (pE k t) = Mset k t M := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, mem_appr, pE,
    good, decide_eq_true_eq, Mset]
theorem supp_q (j : Fin t) :
    supporters (I M hk ht s hs) (.inr (.inl j)) = {⟨j.val, by omega⟩} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, mem_appr,
    good, decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff]
theorem supp_p (j : Fin k) : supporters (I M hk ht s hs) (.inr (.inr j)) = Gset k t M := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, mem_appr,
    good, decide_eq_true_eq, Gset]

theorem card_F : (supporters (I M hk ht s hs) (pF k t)).card = t + mm k t := by
  rw [supp_F, Finset.card_union_of_disjoint, card_J, card_O]
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [Jset, Oset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

theorem supp_card_le (x : Pj t k) : (supporters (I M hk ht s hs) x).card ≤ t + mm k t := by
  rcases x with b | j | j
  · cases b
    · rw [show (Sum.inl false : Pj t k) = pE k t from rfl, supp_E, card_M]; omega
    · rw [show (Sum.inl true : Pj t k) = pF k t from rfl, card_F]
  · rw [supp_q]; simp; omega
  · rw [supp_p, card_G]

theorem cF : (I M hk ht s hs).cost (pF k t) = (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) := rfl
theorem cE : (I M hk ht s hs).cost (pE k t) = 2 * (k : ℝ) * ((2 * (k : ℝ) - 1) * t + 1) := rfl
theorem cq (j : Fin t) : (I M hk ht s hs).cost (.inr (.inl j)) = 1 := rfl
theorem cP (j : Fin k) : (I M hk ht s hs).cost (.inr (.inr j)) = (t : ℝ) + s := rfl
theorem budget_eq : (I M hk ht s hs).budget = bud k t M := rfl

theorem costSet_map_q (A : Finset (Fin t)) :
    costSet (I M hk ht s hs) (A.map (qEmb k t)) = (A.card : ℝ) := by
  unfold costSet
  rw [Finset.sum_map]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun j _ => by simp only [qEmb, Function.Embedding.coeFn_mk]; exact cq hk ht hs j)]
  simp

theorem costSet_pre : costSet (I M hk ht s hs) (pre k t) = BG k t := by
  unfold pre
  rw [costSet, Finset.sum_insert pF_notin_map, ← costSet, costSet_map_q, cF]
  simp [BG]

/-! ### Greedy (standard): `F` (tied with the `p_i`), then the `q_j` one by one. -/

theorem costSet_state (A : Finset (Fin t)) :
    costSet (I M hk ht s hs) (insert (pF k t) (A.map (qEmb k t))) =
      (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) + A.card := by
  have hn : pF k t ∉ A.map (qEmb k t) := by simp [pF, qEmb]
  rw [costSet, Finset.sum_insert hn, ← costSet, costSet_map_q, cF]

theorem greedy_aux : ∀ r : ℕ, ∀ A : Finset (Fin t), (Finset.univ \ A).card = r →
    GreedyRun (I M hk ht s hs) (BG k t) .standard (insert (pF k t) (A.map (qEmb k t))) (pre k t) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  intro r
  induction r with
  | zero =>
    intro A hA
    have hAu : A = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hA
      exact Finset.eq_univ_of_forall fun j => hA (Finset.mem_univ j)
    subst hAu
    apply GreedyRun.stop
    intro x hx
    have h1 : insert (pF k t) ((Finset.univ : Finset (Fin t)).map (qEmb k t)) = pre k t := rfl
    rw [h1, costSet_pre]
    have := (I M hk ht s hs).cost_pos x
    linarith
  | succ r ih =>
    intro A hA
    obtain ⟨j, hj⟩ : (Finset.univ \ A).Nonempty := by rw [← Finset.card_pos]; omega
    have hjA : j ∉ A := by simpa using hj
    have hcardA : A.card + 1 ≤ t := by
      have h1 : A.card < (Finset.univ : Finset (Fin t)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
          fun h => hjA (h ▸ Finset.mem_univ j)⟩)
      simp at h1; omega
    have hcardR : (A.card : ℝ) + 1 ≤ t := by exact_mod_cast hcardA
    have hnew : insert (Sum.inr (Sum.inl j) : Pj t k) (insert (pF k t) (A.map (qEmb k t))) =
        insert (pF k t) ((insert j A).map (qEmb k t)) := by
      rw [Finset.map_insert, Finset.insert_comm]; rfl
    refine GreedyRun.step_standard _ _ (Sum.inr (Sum.inl j)) rfl ⟨⟨?_, ?_⟩, fun x hx => ?_⟩ ?_
    · simp only [pF, qEmb, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, not_or]
      refine ⟨by simp, ?_⟩
      rintro ⟨a, ha, h⟩
      have h' : a = j := (qEmb k t).injective h
      exact hjA (h' ▸ ha)
    · rw [costSet_state, cq]; simp only [BG]; linarith
    · obtain ⟨hx1, hx2⟩ := hx
      rw [costSet_state] at hx2
      simp only [BG] at hx2
      have hxc : (I M hk ht s hs).cost x ≤ t - A.card := by linarith
      rw [supp_q]
      rcases x with b | j' | j'
      · cases b
        · exfalso
          rw [show (Sum.inl false : Pj t k) = pE k t from rfl, cE] at hxc
          have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
          have h1 : (t : ℝ) ≤ (2 * (k : ℝ) - 1) * t := by nlinarith
          have h2 : 2 * ((2 * (k : ℝ) - 1) * t + 1) ≤ 2 * (k : ℝ) * ((2 * (k : ℝ) - 1) * t + 1) := by
            apply mul_le_mul_of_nonneg_right <;> linarith
          linarith
        · exact absurd (Finset.mem_insert_self _ _) hx1
      · rw [supp_q]; simp
      · exfalso
        rw [cP] at hxc
        have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
        linarith
    · rw [hnew]
      apply ih
      have : Finset.univ \ insert j A = (Finset.univ \ A).erase j := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
          true_and]; tauto
      rw [this, Finset.card_erase_of_mem hj, hA]; rfl

theorem greedy : IsGreedyOutcome (I M hk ht s hs) .standard (BG k t) ∅ (pre k t) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  refine GreedyRun.step_standard _ _ (pF k t) rfl
    ⟨⟨Finset.notMem_empty _, by simp [costSet, cF, BG]⟩,
      fun x _ => by rw [card_F]; exact supp_card_le hk ht hs x⟩ ?_
  have := greedy_aux (M := M) hk ht hs _ ∅ rfl
  simpa using this

/-! ### Three-piece sums over `Fin N`. -/

theorem sum_three (N a b : ℕ) (hab : a ≤ b) (hbN : b ≤ N) (x y z : ℝ) :
    ∑ i : Fin N, (if i.val < a then x else if i.val < b then y else z) =
      (a : ℝ) * x + ((b : ℝ) - a) * y + ((N : ℝ) - b) * z := by
  have hf := Fin.sum_univ_eq_sum_range (fun m => if m < a then x else if m < b then y else z) N
  rw [hf, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le a)
    (hab.trans hbN), ← Finset.sum_Ico_consecutive _ hab hbN]
  have e1 : ∑ m ∈ Finset.Ico 0 a, (if m < a then x else if m < b then y else z) = (a : ℝ) * x := by
    rw [Finset.sum_congr rfl (g := fun _ => x) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp
  have e2 : ∑ m ∈ Finset.Ico a b, (if m < a then x else if m < b then y else z) =
      ((b : ℝ) - a) * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
  have e3 : ∑ m ∈ Finset.Ico b N, (if m < a then x else if m < b then y else z) =
      ((N : ℝ) - b) * z := by
    rw [Finset.sum_congr rfl (g := fun _ => z) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_neg (by omega)])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hbN]
  rw [e1, e2, e3]; ring

theorem sum_four (N a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcN : c ≤ N) (x y z w : ℝ) :
    ∑ i : Fin N, (if i.val < a then x else if i.val < b then y else if i.val < c then z else w) =
      (a : ℝ) * x + ((b : ℝ) - a) * y + ((c : ℝ) - b) * z + ((N : ℝ) - c) * w := by
  have hf := Fin.sum_univ_eq_sum_range
    (fun m => if m < a then x else if m < b then y else if m < c then z else w) N
  rw [hf, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le a)
    ((hab.trans hbc).trans hcN), ← Finset.sum_Ico_consecutive _ hab (hbc.trans hcN),
    ← Finset.sum_Ico_consecutive _ hbc hcN]
  have e1 : ∑ m ∈ Finset.Ico 0 a,
      (if m < a then x else if m < b then y else if m < c then z else w) = (a : ℝ) * x := by
    rw [Finset.sum_congr rfl (g := fun _ => x) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp
  have e2 : ∑ m ∈ Finset.Ico a b,
      (if m < a then x else if m < b then y else if m < c then z else w) = ((b : ℝ) - a) * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
  have e3 : ∑ m ∈ Finset.Ico b c,
      (if m < a then x else if m < b then y else if m < c then z else w) = ((c : ℝ) - b) * z := by
    rw [Finset.sum_congr rfl (g := fun _ => z) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_neg (by omega), if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hbc]
  have e4 : ∑ m ∈ Finset.Ico c N,
      (if m < a then x else if m < b then y else if m < c then z else w) = ((N : ℝ) - c) * w := by
    rw [Finset.sum_congr rfl (g := fun _ => w) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hcN]
  rw [e1, e2, e3, e4]; ring

/-! ### Equal-Split payments: `j`-voters `2k`, members `0`, outsiders `2k-1`. -/

variable (k t M) in
def πv (i : Fin (t + 2 * mm k t + M)) : ℝ :=
  if i.val < t then 2 * (k : ℝ) else if i.val < t + mm k t then 0
  else if i.val < t + 2 * mm k t then 2 * (k : ℝ) - 1 else 0

theorem card_F_real : ((supporters (I M hk ht s hs) (pF k t)).card : ℝ) = 2 * (k : ℝ) * t + 1 := by
  rw [card_F]; push_cast; rw [mm_cast t hk]; ring

theorem es_val : equalSplitPayment (I M hk ht s hs) (pre k t) = πv k t M := by
  have hm := mm_pos k t
  funext i
  unfold equalSplitPayment πv
  have hden : (2 * (k : ℝ) * t + 1) ≠ 0 := by positivity
  by_cases h1 : i.val < t
  · have hne : pF k t ≠ (Sum.inr (Sum.inl ⟨i.val, h1⟩) : Pj t k) := by simp [pF]
    have : pre k t ∩ (I M hk ht s hs).approvals i = {pF k t, Sum.inr (Sum.inl ⟨i.val, h1⟩)} := by
      ext x
      rw [Finset.mem_inter, mem_pre, mem_appr]
      rcases x with b | j | j
      · cases b <;> simp [pF, good] <;> omega
      · simp [pF, good, Fin.ext_iff]; omega
      · simp [pF, good]
    rw [this, if_pos h1, Finset.sum_pair hne, card_F_real, supp_q, cF, cq]
    simp only [Finset.card_singleton, Nat.cast_one, div_one]
    field_simp
    ring
  by_cases h2 : i.val < t + mm k t
  · have : pre k t ∩ (I M hk ht s hs).approvals i = ∅ := by
      ext x
      rw [Finset.mem_inter, mem_pre, mem_appr]
      rcases x with b | j | j
      · cases b <;> simp [pF, good] <;> omega
      · simp [pF, good]; omega
      · simp [pF, good]
    rw [this, if_neg h1, if_pos h2, Finset.sum_empty]
  by_cases h3 : i.val < t + 2 * mm k t
  · have : pre k t ∩ (I M hk ht s hs).approvals i = {pF k t} := by
      ext x
      rw [Finset.mem_inter, mem_pre, mem_appr]
      rcases x with b | j | j
      · cases b <;> simp [pF, good] <;> omega
      · simp [pF, good]; omega
      · simp [pF, good]
    rw [this, if_neg h1, if_neg h2, if_pos h3, Finset.sum_singleton, card_F_real, cF]
    field_simp
  · have : pre k t ∩ (I M hk ht s hs).approvals i = ∅ := by
      ext x
      rw [Finset.mem_inter, mem_pre, mem_appr]
      rcases x with b | j | j
      · cases b <;> simp [pF, good] <;> omega
      · simp [pF, good]; omega
      · simp [pF, good]
    rw [this, if_neg h1, if_neg h2, if_neg h3, Finset.sum_empty]

/-! ### Rebalancing: water level `L = 2k`. -/

variable (k t M) in
def bv (i : Fin (t + 2 * mm k t + M)) : ℝ :=
  if i.val < t then 0 else if i.val < t + mm k t then 2 * (k : ℝ)
  else if i.val < t + 2 * mm k t then 1 else 2 * (k : ℝ)

variable (k t M) in
def αA : ℝ := ((mm k t : ℝ) * (2 * (k : ℝ) + 1) + 2 * (k : ℝ) * M) / bud k t M

variable (k t M) in
def αE : ℝ := 2 * (k : ℝ) * ((t + 2 * mm k t + M : ℕ) : ℝ) / bud k t M

theorem sum_bv : ∑ i, bv k t M i = (mm k t : ℝ) * (2 * (k : ℝ) + 1) + 2 * (k : ℝ) * M := by
  unfold bv
  rw [sum_four (t + 2 * mm k t + M) t (t + mm k t) (t + 2 * mm k t) (by omega) (by omega) (by omega)]
  push_cast; ring

include hk in
theorem sum_πv : ∑ i, πv k t M i = BG k t := by
  unfold πv
  rw [sum_four (t + 2 * mm k t + M) t (t + mm k t) (t + 2 * mm k t) (by omega) (by omega) (by omega)]
  push_cast
  rw [mm_cast t hk]; unfold BG; ring

theorem water : IsRebalanced (I M hk ht s hs) (αA k t M) (equalSplitPayment (I M hk ht s hs) (pre k t)) (bv k t M) ∧
    IsMinimumEndowment (equalSplitPayment (I M hk ht s hs) (pre k t)) (bv k t M) (2 * (k : ℝ)) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply rebalancing_water_filling_is_optimal
  · intro i
    rw [es_val]
    unfold bv πv
    split_ifs
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  · rw [sum_bv, αA, budget_eq, div_mul_cancel₀ _ (bud_pos t M hk).ne']
  · exact ⟨⟨0, by omega⟩, by rw [es_val]; simp [πv, ht]⟩

theorem profile : IsPreallocationProfile (I M hk ht s hs) (pre k t) (αA k t M)
    (equalSplitPayment (I M hk ht s hs) (pre k t)) (bv k t M) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by unfold αA; have := bud_pos t M hk; positivity, ⟨fun i => ?_, ?_⟩, (water hk ht hs).1⟩
  · rw [es_val]; unfold πv; split_ifs <;> linarith
  · rw [es_val, sum_πv hk, costSet_pre]

theorem minshare : IsMinimumVoterBudgetShare (I M hk ht s hs)
    (equalSplitPayment (I M hk ht s hs) (pre k t)) (bv k t M) (αE k t M) :=
  ⟨_, (water hk ht hs).2, rfl⟩

/-! ### MES: buys `E` at rate `1/m` (tied with the `p_i`), exhausting the members. -/

variable (k t M) in
def mR : ℝ := (2 * (k : ℝ) - 1) * t + 1

include hk in
theorem mR_pos : 0 < mR k t := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold mR; nlinarith

theorem bv_M (i : Fin (t + 2 * mm k t + M)) (hi : i ∈ Mset k t M) : bv k t M i = 2 * (k : ℝ) := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_pos hi.2]

theorem bv_J (i : Fin (t + 2 * mm k t + M)) (hi : i ∈ Jset k t M) : bv k t M i = 0 := by
  simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_pos hi]

theorem G_eq : Gset k t M = Jset k t M ∪ Mset k t M := by
  ext i; simp only [Gset, Jset, Mset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem JM_disj : Disjoint (Jset k t M) (Mset k t M) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [Jset, Mset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

variable (k t M) in
def s0 : MESState (t + 2 * mm k t + M) (Pj t k) := ⟨pre k t, bv k t M⟩

variable (k t M) in
def r1 (i : Fin (t + 2 * mm k t + M)) : ℝ :=
  if i.val < t then 0 else if i.val < t + mm k t then 0
  else if i.val < t + 2 * mm k t then 1 else 2 * (k : ℝ)

variable (k t M) in
def s1 : MESState (t + 2 * mm k t + M) (Pj t k) := ⟨fin3 k t, r1 k t M⟩

include hk in
theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset k t M, c = mR k t * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul, mm_cast t hk]; rfl

theorem cE' : (I M hk ht s hs).cost (pE k t) = 2 * (k : ℝ) * mR k t := rfl

include hk in
theorem rho_cE : 1 / mR k t * (2 * (k : ℝ) * mR k t) = 2 * (k : ℝ) := by
  have := (mR_pos hk (t := t)).ne'
  field_simp

theorem rate_E : MESRate (I M hk ht s hs) (I M hk ht s hs).cost (s0 k t M) (pE k t) (1 / mR k t) := by
  have := mR_pos hk (t := t)
  refine ⟨by positivity, ?_⟩
  rw [supp_E]
  simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => 2 * (k : ℝ)) (fun i hi => by
    rw [bv_M i hi, cE', rho_cE hk, min_self]), sum_M_const hk, cE']
  ring

theorem rate_E_ge (σ : ℝ) (h : MESRate (I M hk ht s hs) (I M hk ht s hs).cost (s0 k t M) (pE k t) σ) :
    1 / mR k t ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E] at hsum
  have hle : ∑ i ∈ Mset k t M, min ((s0 k t M).remaining i) (σ * (I M hk ht s hs).cost (pE k t)) ≤
      ∑ _i ∈ Mset k t M, σ * (I M hk ht s hs).cost (pE k t) :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, sum_M_const hk] at hle
  have hc := (I M hk ht s hs).cost_pos (pE k t)
  have hm := mR_pos hk (t := t)
  rw [div_le_iff₀ hm]
  nlinarith

theorem rate_p_ge (j : Fin k) (σ : ℝ)
    (h : MESRate (I M hk ht s hs) (I M hk ht s hs).cost (s0 k t M) (.inr (.inr j)) σ) :
    1 / mR k t ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_p, G_eq, Finset.sum_union JM_disj, cP] at hsum
  have h0 : ∑ i ∈ Jset k t M, min ((s0 k t M).remaining i) (σ * ((t : ℝ) + s)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    simp only [s0]; rw [bv_J i hi]; exact min_le_left _ _
  have hle : ∑ i ∈ Mset k t M, min ((s0 k t M).remaining i) (σ * ((t : ℝ) + s)) ≤
      ∑ _i ∈ Mset k t M, σ * ((t : ℝ) + s) := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const hk] at hle
  have hm := mR_pos hk (t := t)
  have hts : (0 : ℝ) < t + s := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
                                   linarith
  rw [div_le_iff₀ hm]
  nlinarith

theorem funds_E : SupporterFunds (I M hk ht s hs) (s0 k t M) (pE k t) = 2 * (k : ℝ) * mR k t := by
  unfold SupporterFunds; rw [supp_E]; simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => 2 * (k : ℝ)) (fun i hi => bv_M i hi), sum_M_const hk]
  ring

theorem notin_pre (x : Pj t k) (hx : x ∉ pre k t) :
    x = pE k t ∨ ∃ j : Fin k, x = .inr (.inr j) := by
  rw [mem_pre] at hx
  rcases x with b | j | j
  · cases b
    · exact Or.inl rfl
    · exact absurd (Or.inl rfl) hx
  · exact absurd (Or.inr ⟨j, rfl⟩) hx
  · exact Or.inr ⟨j, rfl⟩

theorem select1 : MESSelects (I M hk ht s hs) (I M hk ht s hs).cost (s0 k t M) (pE k t) (1 / mR k t) := by
  refine ⟨⟨by simp [s0, mem_pre, pE, pF], by rw [funds_E, cE']⟩,
    ⟨rate_E hk ht hs, fun σ h => rate_E_ge hk ht hs σ h⟩, fun q σ hq hσ => ?_⟩
  rcases notin_pre q hq.1 with rfl | ⟨j, rfl⟩
  · exact rate_E_ge hk ht hs σ hσ.1
  · exact rate_p_ge hk ht hs j σ hσ.1

theorem next1 : s1 k t M = mesNext (I M hk ht s hs) (I M hk ht s hs).cost (s0 k t M) (pE k t) (1 / mR k t) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext i
  rw [supp_E]
  by_cases hi : i ∈ Mset k t M
  · rw [if_pos hi, bv_M i hi, cE', rho_cE hk, min_self, sub_self]
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; rw [if_neg (by omega), if_pos hi.2]
  · rw [if_neg hi]
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1 bv
    split_ifs <;> first | rfl | omega

theorem terminal : MESTerminal (I M hk ht s hs) (s1 k t M) := by
  intro x hx
  have hx' : x ∉ pre k t := fun h => hx (Finset.mem_insert_of_mem h)
  rcases notin_pre x hx' with rfl | ⟨j, rfl⟩
  · exact absurd (Finset.mem_insert_self _ _) hx
  unfold SupporterFunds
  rw [supp_p, cP]
  simp only [s1]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; split_ifs <;> first | rfl | omega)]
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  linarith

theorem mes : IsCostMESOutcome (I M hk ht s hs) (pre k t) (bv k t M) (fin3 k t) :=
  ⟨s1 k t M, MESRun.step (s0 k t M) (s1 k t M) (s1 k t M) (pE k t) _ (select1 hk ht hs) (next1 hk ht hs)
    (MESRun.refl _), terminal hk ht hs, rfl⟩

/-! ### The violation: group `N' = J ∪ M`, `Q = {p_i}`. -/

theorem costQ : costSet (I M hk ht s hs) (Qset k t) = (k : ℝ) * ((t : ℝ) + s) := by
  unfold costSet Qset
  rw [Finset.sum_map]
  rw [Finset.sum_congr rfl (g := fun _ => (t : ℝ) + s) (fun j _ => by
    simp only [pEmb, Function.Embedding.coeFn_mk]; exact cP hk ht hs j)]
  simp; ring

theorem hQ : Qset k t ⊆ commonApproved (I M hk ht s hs) (Gset k t M) \ fin3 k t := by
  intro x hx
  rw [Qset, Finset.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  change (Sum.inr (Sum.inr j) : Pj t k) ∈ _
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
  · simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_appr]; simp [good, hi]
  · simp [fin3, mem_pre, pE, pF]

theorem violation (a : ℝ)
    (hθ : (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) + 1 + (k : ℝ) * ((t : ℝ) + s) ≤
      a * (2 * (k : ℝ) * t + 1) * bud k t M / ((t + 2 * mm k t + M : ℕ) : ℝ))
    (i : Fin (t + 2 * mm k t + M)) (hi : i ∈ Gset k t M) :
    ¬ (a * ((Gset k t M).card : ℝ) * (I M hk ht s hs).budget / ((t + 2 * mm k t + M : ℕ) : ℝ) <
      costSatisfaction (I M hk ht s hs) i (fin3 k t) + costSet (I M hk ht s hs) (Qset k t)) := by
  have hm := mm_pos k t
  have hthr : a * ((Gset k t M).card : ℝ) * (I M hk ht s hs).budget /
      ((t + 2 * mm k t + M : ℕ) : ℝ) =
      a * (2 * (k : ℝ) * t + 1) * bud k t M / ((t + 2 * mm k t + M : ℕ) : ℝ) := by
    rw [card_G, budget_eq]
    have hG : ((t + mm k t : ℕ) : ℝ) = 2 * (k : ℝ) * t + 1 := by
      push_cast; rw [mm_cast t hk]; ring
    rw [hG]
  rw [hthr, costQ, not_lt]
  refine le_trans (le_of_eq ?_) hθ
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < t
  · have hne : pF k t ≠ (Sum.inr (Sum.inl ⟨i.val, h1⟩) : Pj t k) := by simp [pF]
    have : fin3 k t ∩ (I M hk ht s hs).approvals i = {pF k t, Sum.inr (Sum.inl ⟨i.val, h1⟩)} := by
      ext x
      rw [Finset.mem_inter, fin3, Finset.mem_insert, mem_pre, mem_appr]
      rcases x with b | j | j
      · cases b <;> simp [pF, pE, good] <;> omega
      · simp [pF, pE, good, Fin.ext_iff]; omega
      · simp [pF, pE, good]
    rw [this, costSet, Finset.sum_pair hne, cF, cq]
  · have : fin3 k t ∩ (I M hk ht s hs).approvals i = {pE k t} := by
      ext x
      rw [Finset.mem_inter, fin3, Finset.mem_insert, mem_pre, mem_appr]
      rcases x with b | j | j
      · cases b <;> simp [pF, pE, good] <;> omega
      · simp [pF, pE, good]; omega
      · simp [pF, pE, good]
    rw [this, costSet, Finset.sum_singleton, cE]
    ring

end T3KA

end MixedPB

open MixedPB in
theorem solution (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : 1 - 1 / (4 * (k : ℝ)) < θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsCostMESOutcome I pre b Pstar →
      EJRPlusK I (θ * α) k Pstar := by
  intro h
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set c : ℝ := 1 - 1 / (4 * (k : ℝ)) with hcdef
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    have : 1 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  set θ1 : ℝ := (θ + c) / 2 with hθ1def
  have hθ1 : 0 < θ - θ1 := by rw [hθ1def]; linarith
  have hθ10 : 0 ≤ θ1 := by rw [hθ1def]; linarith
  set ε : ℝ := θ1 - c with hεdef
  have hε : 0 < ε := by rw [hεdef, hθ1def]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  set t : ℕ := N + 1 with htdef
  have ht : 0 < t := Nat.succ_pos N
  have htR : 1 / ε < (t : ℝ) := by rw [htdef]; push_cast; linarith
  have hεt : 1 < ε * t := by
    rw [div_lt_iff₀ hε] at htR; linarith
  set s : ℝ := (θ1 * (2 * (k : ℝ) * (2 * (k : ℝ) * t + 1)) -
      ((2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) + 1 + (k : ℝ) * t)) / k with hsdef
  have hθe : θ1 = c + ε := by rw [hεdef]; ring
  have hs : 0 < s := by
    rw [hsdef]
    apply div_pos _ hk0
    have hid : θ1 * (2 * (k : ℝ) * (2 * (k : ℝ) * t + 1)) -
        ((2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) + 1 + (k : ℝ) * t) =
        ε * (4 * (k : ℝ) ^ 2 * t + 2 * k) - 1 / 2 := by
      rw [hθe, hcdef]; field_simp; ring
    rw [hid]
    have htR0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : ε * t ≤ ε * (4 * (k : ℝ) ^ 2 * t) := by
      have hk2 : (1 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
      have : (t : ℝ) ≤ 4 * (k : ℝ) ^ 2 * t := by
        have := mul_le_mul_of_nonneg_right hk2 htR0; linarith
      exact mul_le_mul_of_nonneg_left this hε.le
    nlinarith
  have hθ' : (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) + 1 + (k : ℝ) * ((t : ℝ) + s) ≤
      θ1 * (2 * (k : ℝ) * (2 * (k : ℝ) * t + 1)) := by
    rw [hsdef]; apply le_of_eq; field_simp; ring
  -- idle voters
  set m : ℝ := (T3KA.mm k t : ℝ) with hmdef
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set M : ℕ := ⌈θ1 * ((t : ℝ) + 2 * m) / (θ - θ1)⌉₊ with hMdef
  have hMR : θ1 * ((t : ℝ) + 2 * m) ≤ (M : ℝ) * (θ - θ1) := by
    have := Nat.le_ceil (θ1 * ((t : ℝ) + 2 * m) / (θ - θ1))
    rw [← hMdef, div_le_iff₀ hθ1] at this; exact this
  have hn : ((t + 2 * T3KA.mm k t + M : ℕ) : ℝ) = t + 2 * m + M := by push_cast; rfl
  have hnpos : (0 : ℝ) < t + 2 * m + M := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hαb : T3KA.αA k t M * T3KA.bud k t M = m * (2 * (k : ℝ) + 1) + 2 * (k : ℝ) * M := by
    unfold T3KA.αA; rw [div_mul_cancel₀ _ (T3KA.bud_pos t M hk).ne']
  have hthr : (2 * (k : ℝ) * t + 1) * (2 * (k : ℝ) - 1) + 1 + (k : ℝ) * ((t : ℝ) + s) ≤
      θ * T3KA.αA k t M * (2 * (k : ℝ) * t + 1) * T3KA.bud k t M /
        ((t + 2 * T3KA.mm k t + M : ℕ) : ℝ) := by
    refine hθ'.trans ?_
    rw [hn, le_div_iff₀ hnpos]
    have e : θ * T3KA.αA k t M * (2 * (k : ℝ) * t + 1) * T3KA.bud k t M =
        θ * (2 * (k : ℝ) * t + 1) * (T3KA.αA k t M * T3KA.bud k t M) := by ring
    rw [e, hαb]
    have htk : (0 : ℝ) < 2 * (k : ℝ) * t + 1 := by positivity
    have key : θ1 * (2 * (k : ℝ)) * (t + 2 * m + M) ≤
        θ * (m * (2 * (k : ℝ) + 1) + 2 * (k : ℝ) * M) := by
      have hθ0 : 0 ≤ θ := by linarith
      have h1 : 0 ≤ θ * m * (2 * (k : ℝ) + 1) := by positivity
      nlinarith
    nlinarith
  have hE := h (T3KA.I M hk ht s hs) (T3KA.BG k t) (T3KA.pre k t) (T3KA.fin3 k t)
    (T3KA.αA k t M) (equalSplitPayment (T3KA.I M hk ht s hs) (T3KA.pre k t))
    (T3KA.bv k t M) (T3KA.greedy hk ht hs) rfl (T3KA.profile hk ht hs) (T3KA.mes hk ht hs)
  obtain ⟨i, hi, hlt⟩ := hE (T3KA.Gset k t M) ⟨⟨0, by omega⟩, by simp [T3KA.Gset]; omega⟩
    (T3KA.Qset k t) (T3KA.hQ hk ht hs) T3KA.card_Q
  exact T3KA.violation hk ht hs (θ * T3KA.αA k t M) hthr i hi hlt
