-- Prove2me | solution 1 for MixedPB.theorem_3_ejr_plus_k_fails_above_one_minus_one_over_four_k_plus_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:58:33.552809+00:00
-- url     : https://prove2.me/submissions/9a798e80-c103-43a8-ac76-72435206390c

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace T3KQ

/-! Parametric family (`k ≥ 1`, `s > 0`).  Voters `Fin (4k+1)`: `0 = j`, members `[1, 2k+1)`,
outsiders `[2k+1, 4k+1)`.  Projects `Fin (k+3)`: `0 = F` (cost `4k²-1`, approved by `j` and
the outsiders), `1 = q` (cost `1`, approved by `j`), `2 = E` (cost `4k²`, approved by the
members), and `p_t` (`3 ≤ t`, cost `1+s`, approved by `j` and the members). -/

variable (k : ℕ)

def appr (i : Fin (4 * k + 1)) : Finset (Fin (k + 3)) :=
  Finset.univ.filter fun p =>
    (i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < 2 * k + 1 ∧ 2 ≤ p.val) ∨
      (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1 ∧ p.val = 0)

def cst (s : ℝ) (p : Fin (k + 3)) : ℝ :=
  if p.val = 0 then 4 * (k : ℝ) ^ 2 - 1 else if p.val = 1 then 1
  else if p.val = 2 then 4 * (k : ℝ) ^ 2 else 1 + s

def bud : ℝ := 8 * (k : ℝ) ^ 2 + 2 * k

variable {k}

def I (hk : 0 < k) (s : ℝ) (hs : 0 < s) : Instance (4 * k + 1) (Fin (k + 3)) where
  budget := bud k
  approvals := appr k
  cost := cst k s
  n_pos := by omega
  budget_pos := by
    unfold bud; have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  cost_pos := fun p => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold cst; split_ifs <;> nlinarith
  support_nonempty := fun p => by
    by_cases h : p.val = 2
    · exact ⟨⟨1, by omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨0, by omega⟩, by simp [appr]; omega⟩

/-! ### Voter and project sets. -/

variable (k) in
def Jset : Finset (Fin (4 * k + 1)) := Finset.univ.filter fun i => i.val < 1
variable (k) in
def Mset : Finset (Fin (4 * k + 1)) := Finset.univ.filter fun i => 1 ≤ i.val ∧ i.val < 2 * k + 1
variable (k) in
def Oset : Finset (Fin (4 * k + 1)) :=
  Finset.univ.filter fun i => 2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1
variable (k) in
def Gset : Finset (Fin (4 * k + 1)) := Finset.univ.filter fun i => i.val < 2 * k + 1

variable (k) in
def j0 : Fin (4 * k + 1) := ⟨0, by omega⟩
variable (k) in
def pF : Fin (k + 3) := ⟨0, by omega⟩
variable (k) in
def pq : Fin (k + 3) := ⟨1, by omega⟩
variable (k) in
def pE : Fin (k + 3) := ⟨2, by omega⟩

variable (k) in
def pre : Finset (Fin (k + 3)) := Finset.univ.filter fun p => p.val < 2
variable (k) in
def fin3 : Finset (Fin (k + 3)) := Finset.univ.filter fun p => p.val < 3
variable (k) in
def Qset : Finset (Fin (k + 3)) := Finset.univ.filter fun p => 3 ≤ p.val ∧ p.val < k + 3

variable (k) in
def BG : ℝ := 4 * (k : ℝ) ^ 2

variable (hk : 0 < k) {s : ℝ} (hs : 0 < s)

theorem mem_appr (i : Fin (4 * k + 1)) (p : Fin (k + 3)) :
    p ∈ (I hk s hs).approvals i ↔
      ((i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < 2 * k + 1 ∧ 2 ≤ p.val) ∨
        (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1 ∧ p.val = 0)) := by
  simp [I, appr]

theorem mem_supp (p : Fin (k + 3)) (i : Fin (4 * k + 1)) :
    i ∈ supporters (I hk s hs) p ↔
      ((i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < 2 * k + 1 ∧ 2 ≤ p.val) ∨
        (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1 ∧ p.val = 0)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr hk hs i p

theorem cost_eq (p : Fin (k + 3)) : (I hk s hs).cost p = cst k s p := rfl

theorem budget_eq : (I hk s hs).budget = bud k := rfl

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

theorem card_J : (Jset k).card = 1 := card_filter_lt _ _ (by omega)
theorem card_M : (Mset k).card = 2 * k := by
  rw [Mset, card_filter_Ico _ _ _ (by omega)]; omega
theorem card_O : (Oset k).card = 2 * k := by
  rw [Oset, card_filter_Ico _ _ _ le_rfl]; omega
theorem card_G : (Gset k).card = 2 * k + 1 := card_filter_lt _ _ (by omega)
theorem card_Q : (Qset k).card = k := by
  rw [Qset, card_filter_Ico _ _ _ le_rfl]; omega

theorem supp_F : supporters (I hk s hs) (pF k) = Jset k ∪ Oset k := by
  ext i; rw [mem_supp]; simp only [Jset, Oset, pF, Fin.val_mk, and_true, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_q : supporters (I hk s hs) (pq k) = Jset k := by
  ext i; rw [mem_supp]; simp only [Jset, pq, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_E : supporters (I hk s hs) (pE k) = Mset k := by
  ext i; rw [mem_supp]; simp only [Mset, pE, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_p (p : Fin (k + 3)) (hp : 3 ≤ p.val) : supporters (I hk s hs) p = Gset k := by
  ext i; rw [mem_supp]; simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem G_eq : Gset k = insert (j0 k) (Mset k) := by
  ext i; simp only [Gset, Mset, j0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
theorem j0_notin : j0 k ∉ Mset k := by simp only [Mset, j0, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem card_F : (supporters (I hk s hs) (pF k)).card = 2 * k + 1 := by
  rw [supp_F, Finset.card_union_of_disjoint, card_J, card_O]
  · omega
  · rw [Finset.disjoint_left]; intro i h1 h2; simp only [Jset, Oset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

theorem supp_card_le (p : Fin (k + 3)) : (supporters (I hk s hs) p).card ≤ 2 * k + 1 := by
  by_cases h0 : p.val = 0
  · have : p = pF k := Fin.ext h0
    rw [this, card_F]
  by_cases h1 : p.val = 1
  · have : p = pq k := Fin.ext h1
    rw [this, supp_q, card_J]; omega
  by_cases h2 : p.val = 2
  · have : p = pE k := Fin.ext h2
    rw [this, supp_E, card_M]; omega
  rw [supp_p hk hs p (by omega), card_G]

theorem cF : (I hk s hs).cost (pF k) = 4 * (k : ℝ) ^ 2 - 1 := by
  simp [cost_eq, cst, pF]
theorem cq : (I hk s hs).cost (pq k) = 1 := by simp [cost_eq, cst, pq]
theorem cE : (I hk s hs).cost (pE k) = 4 * (k : ℝ) ^ 2 := by
  simp [cost_eq, cst, pE]
theorem cP (p : Fin (k + 3)) (hp : 3 ≤ p.val) : (I hk s hs).cost p = 1 + s := by
  simp only [cost_eq, cst]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem pre_eq : pre k = {pF k, pq k} := by
  ext p; simp only [pre, pF, pq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
theorem pF_ne_pq : pF k ≠ pq k := by simp [pF, pq, Fin.ext_iff]

theorem costSet_pre : costSet (I hk s hs) (pre k) = 4 * (k : ℝ) ^ 2 := by
  rw [pre_eq, costSet, Finset.sum_pair pF_ne_pq, cF, cq]; ring

/-! ### Greedy (standard): `F` (tied with the `p_t` at support `2k+1`), then `q`. -/

theorem greedy : IsGreedyOutcome (I hk s hs) .standard (BG k) ∅ (pre k) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine GreedyRun.step_standard _ _ (pF k) rfl
    ⟨⟨Finset.notMem_empty _, by simp [costSet, cF, BG]⟩,
      fun q _ => by rw [card_F]; exact supp_card_le hk hs q⟩ ?_
  have h1 : insert (pq k) (insert (pF k) (∅ : Finset (Fin (k + 3)))) = pre k := by
    rw [pre_eq]; ext p; simp; tauto
  refine GreedyRun.step_standard _ _ (pq k) rfl
    ⟨⟨by simp [pF_ne_pq.symm], by simp [costSet, cF, cq, BG]⟩, fun q hq => ?_⟩ ?_
  · have hq1 := hq.1
    have hq2 := hq.2
    simp only [insert_empty_eq, costSet, Finset.sum_singleton, cF, BG] at hq2
    have hc : (I hk s hs).cost q ≤ 1 := by linarith
    have hqv : q.val = 1 := by
      by_contra hne
      have hq0 : q.val ≠ 0 := fun h => hq1 (by simp [pF, Fin.ext_iff, h])
      by_cases h2 : q.val = 2
      · have : q = pE k := Fin.ext h2
        rw [this, cE] at hc
        nlinarith
      · rw [cP hk hs q (by omega)] at hc
        linarith
    have : q = pq k := Fin.ext hqv
    rw [this]
  · rw [h1]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    have := (I hk s hs).cost_pos p
    simp only [BG]; linarith

/-! ### Three-piece sums over `Fin N`. -/

theorem sum_three (N a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ N) (x y z : ℝ) :
    ∑ i : Fin N, (if i.val < 1 then x else if i.val < a then y else z) =
      x + ((a : ℝ) - 1) * y + ((N : ℝ) - a) * z := by
  have hf := Fin.sum_univ_eq_sum_range (fun m => if m < 1 then x else if m < a then y else z) N
  rw [hf, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 1 by omega)
    (show 1 ≤ N by omega), ← Finset.sum_Ico_consecutive _ h1 h2]
  have e1 : ∑ m ∈ Finset.Ico 0 1, (if m < 1 then x else if m < a then y else z) = x := by simp
  have e2 : ∑ m ∈ Finset.Ico 1 a, (if m < 1 then x else if m < a then y else z) =
      ((a : ℝ) - 1) * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1]; simp
  have e3 : ∑ m ∈ Finset.Ico a N, (if m < 1 then x else if m < a then y else z) =
      ((N : ℝ) - a) * z := by
    rw [Finset.sum_congr rfl (g := fun _ => z) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_neg (by omega)])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h2]
  rw [e1, e2, e3]; ring

/-! ### Equal-Split payments: `π_j = 2k`, members `0`, outsiders `2k-1`. -/

variable (k) in
def πv (i : Fin (4 * k + 1)) : ℝ :=
  if i.val < 1 then 2 * (k : ℝ) else if i.val < 2 * k + 1 then 0 else 2 * (k : ℝ) - 1

theorem es_val : equalSplitPayment (I hk s hs) (pre k) = πv k := by
  funext i
  unfold equalSplitPayment πv
  by_cases h1 : i.val < 1
  · have : pre k ∩ (I hk s hs).approvals i = pre k := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_appr]; omega
    rw [this, if_pos h1, pre_eq, Finset.sum_pair pF_ne_pq, card_F, supp_q, card_J, cF, cq]
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
    ring
  by_cases h2 : i.val < 2 * k + 1
  · have : pre k ∩ (I hk s hs).approvals i = ∅ := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_pos h2, Finset.sum_empty]
  · have : pre k ∩ (I hk s hs).approvals i = {pF k} := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, pF, Fin.ext_iff, Fin.val_mk]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_neg h2, Finset.sum_singleton, card_F, cF]
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
    ring

/-! ### Rebalancing: water level `L = 2k`. -/

variable (k) in
def bv (i : Fin (4 * k + 1)) : ℝ :=
  if i.val < 1 then 0 else if i.val < 2 * k + 1 then 2 * (k : ℝ) else 1

variable (k) in
def αA : ℝ := (4 * (k : ℝ) ^ 2 + 2 * k) / bud k

variable (k) in
def αE : ℝ := 2 * (k : ℝ) * ((4 * k + 1 : ℕ) : ℝ) / bud k

include hk in
theorem bud_pos : 0 < bud k := by
  unfold bud; have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem sum_bv : ∑ i, bv k i = 4 * (k : ℝ) ^ 2 + 2 * k := by
  unfold bv
  rw [sum_three (4 * k + 1) (2 * k + 1) (by omega) (by omega)]
  push_cast; ring

theorem sum_πv : ∑ i, πv k i = 4 * (k : ℝ) ^ 2 := by
  unfold πv
  rw [sum_three (4 * k + 1) (2 * k + 1) (by omega) (by omega)]
  push_cast; ring

theorem water : IsRebalanced (I hk s hs) (αA k) (equalSplitPayment (I hk s hs) (pre k)) (bv k) ∧
    IsMinimumEndowment (equalSplitPayment (I hk s hs) (pre k)) (bv k) (2 * (k : ℝ)) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply rebalancing_water_filling_is_optimal
  · intro i
    rw [es_val]
    unfold bv πv
    split_ifs
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]; try ring
    · rw [max_eq_right (by linarith)]; try ring
  · rw [sum_bv, αA, budget_eq, div_mul_cancel₀ _ (bud_pos hk).ne']
  · exact ⟨j0 k, by rw [es_val]; simp [πv, j0]⟩

theorem profile : IsPreallocationProfile (I hk s hs) (pre k) (αA k)
    (equalSplitPayment (I hk s hs) (pre k)) (bv k) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by unfold αA; have := bud_pos hk; positivity, ⟨fun i => ?_, ?_⟩, (water hk hs).1⟩
  · rw [es_val]; unfold πv; split_ifs <;> linarith
  · rw [es_val, sum_πv, costSet_pre]

theorem minshare : IsMinimumVoterBudgetShare (I hk s hs) (equalSplitPayment (I hk s hs) (pre k)) (bv k)
    (αE k) := ⟨_, (water hk hs).2, rfl⟩

/-! ### MES: buys `E` at rate `1/(2k)` (tied with the `p_t`), exhausting the members. -/

theorem bv_M (i : Fin (4 * k + 1)) (hi : i ∈ Mset k) :
    bv k i = 2 * (k : ℝ) := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_pos hi.2]

theorem bv_j0 : bv k (j0 k) = 0 := by simp [bv, j0]

variable (k) in
def s0 : MESState (4 * k + 1) (Fin (k + 3)) := ⟨pre k, bv k⟩

variable (k) in
def r1 (i : Fin (4 * k + 1)) : ℝ :=
  if i.val < 1 then 0 else if i.val < 2 * k + 1 then 0 else 1

variable (k) in
def s1 : MESState (4 * k + 1) (Fin (k + 3)) := ⟨fin3 k, r1 k⟩

theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset k, c = 2 * (k : ℝ) * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul]; push_cast; ring

include hk in
theorem rho_cE : 1 / (2 * (k : ℝ)) * (4 * (k : ℝ) ^ 2) = 2 * (k : ℝ) := by
  have : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                           exact this.ne'
  field_simp; ring

theorem rate_E : MESRate (I hk s hs) (I hk s hs).cost (s0 k) (pE k) (1 / (2 * (k : ℝ))) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [supp_E]
  simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => 2 * (k : ℝ)) (fun i hi => by
    rw [bv_M i hi, cE, rho_cE hk, min_self]), sum_M_const, cE]
  ring

theorem rate_E_ge (σ : ℝ) (h : MESRate (I hk s hs) (I hk s hs).cost (s0 k) (pE k) σ) :
    1 / (2 * (k : ℝ)) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E] at hsum
  have hle : ∑ i ∈ Mset k, min ((s0 k).remaining i) (σ * (I hk s hs).cost (pE k)) ≤
      ∑ _i ∈ Mset k, σ * (I hk s hs).cost (pE k) := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, sum_M_const] at hle
  have hc := (I hk s hs).cost_pos (pE k)
  have hk1 : (0 : ℝ) < 2 * k := by have : (0 : ℝ) < k := by exact_mod_cast hk
                                   positivity
  rw [div_le_iff₀ hk1]
  nlinarith

theorem rate_p_ge (p : Fin (k + 3)) (hp : 3 ≤ p.val) (σ : ℝ)
    (h : MESRate (I hk s hs) (I hk s hs).cost (s0 k) p σ) : 1 / (2 * (k : ℝ)) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_p hk hs p hp, G_eq, Finset.sum_insert j0_notin, cP hk hs p hp] at hsum
  have h0 : min ((s0 k).remaining (j0 k)) (σ * (1 + s)) ≤ 0 := by
    simp only [s0]; rw [bv_j0]; exact min_le_left _ _
  have hle : ∑ i ∈ Mset k, min ((s0 k).remaining i) (σ * (1 + s)) ≤
      ∑ _i ∈ Mset k, σ * (1 + s) := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  have hk1 : (0 : ℝ) < 2 * k := by have : (0 : ℝ) < k := by exact_mod_cast hk
                                   positivity
  rw [div_le_iff₀ hk1]
  nlinarith

theorem funds_E : SupporterFunds (I hk s hs) (s0 k) (pE k) = 4 * (k : ℝ) ^ 2 := by
  unfold SupporterFunds; rw [supp_E]; simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => 2 * (k : ℝ)) (fun i hi => bv_M i hi),
    sum_M_const]
  ring

theorem select1 : MESSelects (I hk s hs) (I hk s hs).cost (s0 k) (pE k) (1 / (2 * (k : ℝ))) := by
  refine ⟨⟨by simp [s0, pre, pE], by rw [funds_E, cE]⟩, ⟨rate_E hk hs, fun σ h => rate_E_ge hk hs σ h⟩,
    fun q σ hq hσ => ?_⟩
  have hq1 := hq.1
  simp only [s0, pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq1
  by_cases h2 : q.val = 2
  · have : q = pE k := Fin.ext h2
    subst this
    exact rate_E_ge hk hs σ hσ.1
  · exact rate_p_ge hk hs q (by omega) σ hσ.1

theorem next1 : s1 k = mesNext (I hk s hs) (I hk s hs).cost (s0 k) (pE k) (1 / (2 * (k : ℝ))) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext p
    simp only [fin3, pre, pE, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.val_mk]
    omega
  · funext i
    rw [supp_E]
    by_cases hi : i ∈ Mset k
    · rw [if_pos hi, bv_M i hi, cE, rho_cE hk, min_self, sub_self]
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1; rw [if_neg (by omega), if_pos hi.2]
    · rw [if_neg hi]
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1 bv
      split_ifs <;> first | rfl | omega

theorem terminal : MESTerminal (I hk s hs) (s1 k) := by
  intro p hp
  simp only [s1, fin3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
  unfold SupporterFunds
  rw [supp_p hk hs p (by omega), cP hk hs p (by omega)]
  simp only [s1]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; split_ifs <;> first | rfl | omega)]
  linarith

theorem mes : IsCostMESOutcome (I hk s hs) (pre k) (bv k) (fin3 k) :=
  ⟨s1 k, MESRun.step (s0 k) (s1 k) (s1 k) (pE k) _ (select1 hk hs) (next1 hk hs) (MESRun.refl _),
    terminal hk hs, rfl⟩

/-! ### The violation: group `N' = {j} ∪ members`, `Q = {p_t}`. -/

theorem costQ : costSet (I hk s hs) (Qset k) = (k : ℝ) * (1 + s) := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => 1 + s) (fun p hp => by
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact cP hk hs p hp.1), Finset.sum_const, card_Q, nsmul_eq_mul]

theorem hQ : Qset k ⊆ commonApproved (I hk s hs) (Gset k) \ fin3 k := by
  intro p hp
  simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
  · simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_appr]; omega
  · simp only [fin3, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem violation (θ : ℝ)
    (hθ : 4 * (k : ℝ) ^ 2 + k * (1 + s) ≤ θ * (2 * (k : ℝ) * (2 * (k : ℝ) + 1)))
    (i : Fin (4 * k + 1)) (hi : i ∈ Gset k) :
    ¬ (θ * αE k * ((Gset k).card : ℝ) * (I hk s hs).budget / ((4 * k + 1 : ℕ) : ℝ) <
      costSatisfaction (I hk s hs) i (fin3 k) + costSet (I hk s hs) (Qset k)) := by
  have hthr : θ * αE k * ((Gset k).card : ℝ) * (I hk s hs).budget / ((4 * k + 1 : ℕ) : ℝ) =
      θ * (2 * (k : ℝ) * (2 * (k : ℝ) + 1)) := by
    rw [card_G, budget_eq, αE]
    have := bud_pos hk
    have : ((4 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
  rw [hthr, costQ, not_lt]
  refine le_trans (le_of_eq ?_) hθ
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < 1
  · have : fin3 k ∩ (I hk s hs).approvals i = pre k := by
      ext p; simp only [Finset.mem_inter, pre, fin3, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_appr]; omega
    rw [this, costSet_pre]
  · have : fin3 k ∩ (I hk s hs).approvals i = {pE k} := by
      ext p; simp only [Finset.mem_inter, fin3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, pE, Fin.ext_iff, Fin.val_mk]
      rw [mem_appr]; omega
    rw [this, costSet, Finset.sum_singleton, cE]

end T3KQ

end MixedPB

open MixedPB in
theorem solution (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : 1 - 1 / (4 * (k : ℝ) + 2) < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I (θ * αE) k Pstar) := by
  intro h
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h42 : (0 : ℝ) < 4 * (k : ℝ) + 2 := by positivity
  set s : ℝ := 1 - (1 - θ) * (4 * (k : ℝ) + 2) with hsdef
  have hs : 0 < s := by
    have h1 : 1 - θ < 1 / (4 * (k : ℝ) + 2) := by linarith
    rw [lt_div_iff₀ h42] at h1
    rw [hsdef]; linarith
  have hθ' : 4 * (k : ℝ) ^ 2 + k * (1 + s) ≤ θ * (2 * (k : ℝ) * (2 * (k : ℝ) + 1)) := by
    rw [hsdef]; nlinarith
  have hBG : (0 : ℝ) ≤ T3KQ.BG k := by unfold T3KQ.BG; positivity
  have hE := h (T3KQ.I hk s hs) .standard (T3KQ.BG k) hBG (T3KQ.pre k) (T3KQ.fin3 k) (T3KQ.αA k)
    (T3KQ.αE k) (equalSplitPayment (T3KQ.I hk s hs) (T3KQ.pre k)) (T3KQ.bv k) (T3KQ.greedy hk hs) rfl
    (T3KQ.profile hk hs) (T3KQ.minshare hk hs) (T3KQ.mes hk hs)
  obtain ⟨i, hi, hlt⟩ := hE (T3KQ.Gset k) ⟨T3KQ.j0 k, by simp [T3KQ.Gset, T3KQ.j0]⟩
    (T3KQ.Qset k) (T3KQ.hQ hk hs) T3KQ.card_Q
  exact T3KQ.violation hk hs θ hθ' i hi hlt
