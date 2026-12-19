-- Prove2me | solution 1 for MixedPB.equal_split_greedy_min_share_ejr_k_violation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:34:34.761912+00:00
-- url     : https://prove2.me/submissions/0ba3eab4-eb4f-4704-a52c-f55faa25af29

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace ESGM

/-! Parametric family (`k ≥ 1`).  `L = k(k+1)(k+2)`, `K = k² + 3k`, `z = (k+3)(k+1)²`.
Voters `Fin (2k+3+z)`: `0 = j`, outsiders `[1, k+2)`, members `[k+2, 2k+3)`, idle voters
`[2k+3, 2k+3+z)` (approving nothing).  Projects `Fin (K+3)`: `0 = F` (cost `k²(k+2)²`, approved
by `j` and the outsiders), `1 = q` (cost `k(k+2)`, approved by `j`), `2 = E` (cost `(k+1)L`,
approved by the members) and `p_t` (`t ≥ 3`, cost `(k+1)²`, approved by `j` and the members). -/

def KK (k : ℕ) : ℕ := k * k + 3 * k
def ZZ (k : ℕ) : ℕ := (k + 3) * (k + 1) ^ 2
def NV (k : ℕ) : ℕ := 2 * k + 3 + ZZ k

variable (k : ℕ)

def appr (i : Fin (NV k)) : Finset (Fin (KK k + 3)) :=
  Finset.univ.filter fun p =>
    (i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < k + 2 ∧ p.val = 0) ∨
      (k + 2 ≤ i.val ∧ i.val < 2 * k + 3 ∧ 2 ≤ p.val)

def Lv : ℝ := (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)

def cst (p : Fin (KK k + 3)) : ℝ :=
  if p.val = 0 then (k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2 else if p.val = 1 then (k : ℝ) * ((k : ℝ) + 2)
  else if p.val = 2 then ((k : ℝ) + 1) * Lv k else ((k : ℝ) + 1) ^ 2

def BG : ℝ := (k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2 + (k : ℝ) * ((k : ℝ) + 2)

def Zr : ℝ := ((k : ℝ) + 3) * ((k : ℝ) + 1) ^ 2

def bud : ℝ := BG k + ((k : ℝ) + 2 + Zr k) * Lv k

variable {k}

theorem kpos_of (hk : 0 < k) : (0 : ℝ) < k := by exact_mod_cast hk

theorem Lv_pos (hk : 0 < k) : 0 < Lv k := by
  have := kpos_of hk; unfold Lv; positivity

def I (hk : 0 < k) : Instance (NV k) (Fin (KK k + 3)) where
  budget := bud k
  approvals := appr k
  cost := cst k
  n_pos := by unfold NV; omega
  budget_pos := by
    have := kpos_of hk
    unfold bud BG Zr Lv; positivity
  cost_pos := fun p => by
    have := kpos_of hk
    have := Lv_pos hk
    unfold cst; split_ifs <;> positivity
  support_nonempty := fun p => by
    by_cases h : p.val = 2
    · exact ⟨⟨k + 2, by unfold NV; omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨0, by unfold NV; omega⟩, by simp [appr]; omega⟩

/-! ### Voter and project sets. -/

variable (k) in
def Jset : Finset (Fin (NV k)) := Finset.univ.filter fun i => i.val < 1
variable (k) in
def Mset : Finset (Fin (NV k)) := Finset.univ.filter fun i => k + 2 ≤ i.val ∧ i.val < 2 * k + 3
variable (k) in
def Gset : Finset (Fin (NV k)) := Finset.univ.filter fun i => i.val < k + 2
variable (k) in
def Hset : Finset (Fin (NV k)) :=
  Finset.univ.filter fun i => i.val < 1 ∨ (k + 2 ≤ i.val ∧ i.val < 2 * k + 3)

variable (k) in
def j0 : Fin (NV k) := ⟨0, by unfold NV; omega⟩
variable (k) in
def pF : Fin (KK k + 3) := ⟨0, by omega⟩
variable (k) in
def pq : Fin (KK k + 3) := ⟨1, by omega⟩
variable (k) in
def pE : Fin (KK k + 3) := ⟨2, by omega⟩

variable (k) in
def pre : Finset (Fin (KK k + 3)) := Finset.univ.filter fun p => p.val < 2
variable (k) in
def fin3 : Finset (Fin (KK k + 3)) := Finset.univ.filter fun p => p.val < 3
variable (k) in
def Qset : Finset (Fin (KK k + 3)) := Finset.univ.filter fun p => 3 ≤ p.val ∧ p.val < KK k + 3

variable (hk : 0 < k)

theorem mem_appr (i : Fin (NV k)) (p : Fin (KK k + 3)) :
    p ∈ (I hk).approvals i ↔
      ((i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < k + 2 ∧ p.val = 0) ∨
        (k + 2 ≤ i.val ∧ i.val < 2 * k + 3 ∧ 2 ≤ p.val)) := by
  simp [I, appr]

theorem mem_supp (p : Fin (KK k + 3)) (i : Fin (NV k)) :
    i ∈ supporters (I hk) p ↔
      ((i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < k + 2 ∧ p.val = 0) ∨
        (k + 2 ≤ i.val ∧ i.val < 2 * k + 3 ∧ 2 ≤ p.val)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr hk i p

theorem cost_eq (p : Fin (KK k + 3)) : (I hk).cost p = cst k p := rfl

theorem budget_eq : (I hk).budget = bud k := rfl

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

theorem card_J : (Jset k).card = 1 := card_filter_lt _ _ (by unfold NV; omega)
theorem card_M : (Mset k).card = k + 1 := by
  rw [Mset, card_filter_Ico _ _ _ (by unfold NV; omega)]; omega
theorem card_G : (Gset k).card = k + 2 := card_filter_lt _ _ (by unfold NV; omega)
theorem card_Q : (Qset k).card = KK k := by
  rw [Qset, card_filter_Ico _ _ _ le_rfl]; omega

theorem supp_F : supporters (I hk) (pF k) = Gset k := by
  ext i; rw [mem_supp]; simp only [Gset, pF, Fin.val_mk, and_true, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_q : supporters (I hk) (pq k) = Jset k := by
  ext i; rw [mem_supp]; simp only [Jset, pq, Fin.val_mk, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_E : supporters (I hk) (pE k) = Mset k := by
  ext i; rw [mem_supp]; simp only [Mset, pE, Fin.val_mk, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_p (p : Fin (KK k + 3)) (hp : 3 ≤ p.val) : supporters (I hk) p = Hset k := by
  ext i; rw [mem_supp]; simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem H_eq : Hset k = insert (j0 k) (Mset k) := by
  ext i; simp only [Hset, Mset, j0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.ext_iff]; omega
theorem j0_notin : j0 k ∉ Mset k := by
  simp only [Mset, j0, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem card_H : (Hset k).card = k + 2 := by
  rw [H_eq, Finset.card_insert_of_notMem j0_notin, card_M]

theorem supp_card_le (p : Fin (KK k + 3)) : (supporters (I hk) p).card ≤ k + 2 := by
  by_cases h0 : p.val = 0
  · have : p = pF k := Fin.ext h0
    rw [this, supp_F, card_G]
  by_cases h1 : p.val = 1
  · have : p = pq k := Fin.ext h1
    rw [this, supp_q, card_J]; omega
  by_cases h2 : p.val = 2
  · have : p = pE k := Fin.ext h2
    rw [this, supp_E, card_M]; omega
  rw [supp_p hk p (by omega), card_H]

theorem cF : (I hk).cost (pF k) = (k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2 := by
  simp [cost_eq, cst, pF]
theorem cq : (I hk).cost (pq k) = (k : ℝ) * ((k : ℝ) + 2) := by simp [cost_eq, cst, pq]
theorem cE : (I hk).cost (pE k) = ((k : ℝ) + 1) * Lv k := by
  simp [cost_eq, cst, pE]
theorem cP (p : Fin (KK k + 3)) (hp : 3 ≤ p.val) : (I hk).cost p = ((k : ℝ) + 1) ^ 2 := by
  simp only [cost_eq, cst]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem pre_eq : pre k = {pF k, pq k} := by
  ext p; simp only [pre, pF, pq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.ext_iff]; omega
theorem pF_ne_pq : pF k ≠ pq k := by simp [pF, pq, Fin.ext_iff]

theorem costSet_pre : costSet (I hk) (pre k) = BG k := by
  rw [pre_eq, costSet, Finset.sum_pair pF_ne_pq, cF, cq, BG]

/-! ### Greedy with large-project tie-breaking: `F` (tied with the `p_t` at support `k+2`,
larger cost), then `q`; the `p_t` no longer fit. -/

theorem afford_F (q : Fin (KK k + 3)) (hq : AffordableAt (I hk) (BG k) {pF k} q) : q = pq k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hq1, hq2⟩ := hq
  rw [costSet, Finset.sum_singleton, cF, BG] at hq2
  have hc : (I hk).cost q ≤ (k : ℝ) * ((k : ℝ) + 2) := by linarith
  apply Fin.ext
  show q.val = 1
  by_contra hne
  have hq0 : q.val ≠ 0 := fun h => hq1 (by simp [pF, Fin.ext_iff, h])
  by_cases h2 : q.val = 2
  · have : q = pE k := Fin.ext h2
    rw [this, cE, Lv] at hc
    nlinarith
  · rw [cP hk q (by omega)] at hc
    nlinarith

theorem greedy : IsLargeTieGreedyOutcome (I hk) (BG k) ∅ (pre k) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hFaff : AffordableAt (I hk) (BG k) ∅ (pF k) :=
    ⟨Finset.notMem_empty _, by simp [costSet, cF, BG]; positivity⟩
  refine LargeTieGreedyRun.step _ _ (pF k)
    ⟨⟨hFaff, fun q _ => by rw [supp_F, card_G]; exact supp_card_le hk q⟩, fun q hq => ?_⟩ ?_
  · have hcard := hq.2 (pF k) hFaff
    rw [supp_F, card_G] at hcard
    by_cases h0 : q.val = 0
    · have : q = pF k := Fin.ext h0
      rw [this]
    by_cases h1 : q.val = 1
    · have : q = pq k := Fin.ext h1
      rw [this, supp_q, card_J] at hcard; omega
    by_cases h2 : q.val = 2
    · have : q = pE k := Fin.ext h2
      rw [this, supp_E, card_M] at hcard; omega
    rw [cP hk q (by omega), cF]
    have h3 : (k : ℝ) + 1 ≤ (k : ℝ) * ((k : ℝ) + 2) := by nlinarith
    have h4 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) * ((k : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    nlinarith
  have hS : insert (pF k) (∅ : Finset (Fin (KK k + 3))) = {pF k} := by simp
  have hqaff : AffordableAt (I hk) (BG k) {pF k} (pq k) :=
    ⟨by simp [pF_ne_pq.symm], by simp [costSet, cF, cq, BG]⟩
  rw [hS]
  refine LargeTieGreedyRun.step _ _ (pq k)
    ⟨⟨hqaff, fun q hq => by rw [afford_F hk q hq]⟩, fun q hq => by rw [afford_F hk q hq.1]⟩ ?_
  have h1 : insert (pq k) {pF k} = pre k := by
    rw [pre_eq]; ext p; simp; tauto
  rw [h1]
  apply LargeTieGreedyRun.stop
  intro p _
  rw [costSet_pre]
  have := (I hk).cost_pos p
  linarith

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

theorem NV_cast : ((NV k : ℕ) : ℝ) = 2 * (k : ℝ) + 3 + Zr k := by
  unfold NV ZZ Zr; push_cast; ring

/-! ### Equal-Split payments: `π_j = L`, outsiders `k²(k+2)`, members and idle `0`. -/

variable (k) in
def πv (i : Fin (NV k)) : ℝ :=
  if i.val < 1 then Lv k else if i.val < k + 2 then (k : ℝ) ^ 2 * ((k : ℝ) + 2) else 0

theorem es_val : equalSplitPayment (I hk) (pre k) = πv k := by
  funext i
  unfold equalSplitPayment πv
  by_cases h1 : i.val < 1
  · have : pre k ∩ (I hk).approvals i = pre k := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_appr]; omega
    rw [this, if_pos h1, pre_eq, Finset.sum_pair pF_ne_pq, supp_F, card_G, supp_q, card_J, cF, cq,
      Lv]
    push_cast; field_simp
    try ring
  by_cases h2 : i.val < k + 2
  · have : pre k ∩ (I hk).approvals i = {pF k} := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, pF, Fin.ext_iff, Fin.val_mk]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_pos h2, Finset.sum_singleton, supp_F, card_G, cF]
    push_cast; field_simp
  · have : pre k ∩ (I hk).approvals i = ∅ := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_neg h2, Finset.sum_empty]

/-! ### Rebalancing: every voter ends with total endowment `L`. -/

variable (k) in
def bv (i : Fin (NV k)) : ℝ :=
  if i.val < 1 then 0 else if i.val < k + 2 then (k : ℝ) * ((k : ℝ) + 2) else Lv k

variable (k) in
def αA : ℝ := ((k : ℝ) + 2 + Zr k) * Lv k / bud k

theorem bud_pos (hk : 0 < k) : 0 < bud k := (I hk).budget_pos

theorem sum_bv : ∑ i, bv k i = ((k : ℝ) + 2 + Zr k) * Lv k := by
  unfold bv
  rw [sum_three (NV k) (k + 2) (by omega) (by unfold NV; omega), NV_cast]
  unfold Lv; push_cast; ring

theorem sum_πv : ∑ i, πv k i = BG k := by
  unfold πv
  rw [sum_three (NV k) (k + 2) (by omega) (by unfold NV; omega)]
  unfold Lv BG; push_cast; ring

theorem rebalanced_of_const {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (J : Instance n P) (α L : ℝ) (π b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = α * J.budget) (hL : ∀ i, π i + b i = L) :
    IsRebalanced J α π b := by
  refine ⟨⟨hb, hsum⟩, L, ⟨fun i => (hL i).ge, ⟨⟨0, J.n_pos⟩, hL _⟩⟩, ?_⟩
  intro b' L' hb' hL'
  have hn : (0 : ℝ) < n := by exact_mod_cast J.n_pos
  have h1 : ∑ _i : Fin n, L' ≤ ∑ i : Fin n, (π i + b' i) :=
    Finset.sum_le_sum fun i _ => hL'.1 i
  have h2 : ∑ i : Fin n, (π i + b' i) = ∑ i : Fin n, (π i + b i) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb'.2, hsum]
  rw [h2, Finset.sum_congr rfl (fun i _ => hL i)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact le_of_mul_le_mul_left h1 hn

theorem αA_mul : αA k * (I hk).budget = ((k : ℝ) + 2 + Zr k) * Lv k := by
  rw [αA, budget_eq, div_mul_cancel₀ _ (bud_pos hk).ne']

theorem profile : IsPreallocationProfile (I hk) (pre k) (αA k)
    (equalSplitPayment (I hk) (pre k)) (bv k) := by
  have hk0 := kpos_of hk
  have hL := Lv_pos hk
  have hZ : 0 ≤ Zr k := by unfold Zr; positivity
  refine ⟨by unfold αA; have := bud_pos hk; positivity, ⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [es_val]; unfold πv; split_ifs <;> positivity
  · rw [es_val, sum_πv, costSet_pre]
  · apply rebalanced_of_const (I hk) (αA k) (Lv k)
    · intro i; unfold bv; split_ifs <;> positivity
    · rw [sum_bv, αA_mul]
    · intro i; rw [es_val]; unfold πv bv Lv
      split_ifs <;> ring

/-! ### MES with large-project tie-breaking: `E` at rate `1/(k+1)` (tied with the `p_t`,
larger cost), exhausting the members. -/

theorem bv_M (i : Fin (NV k)) (hi : i ∈ Mset k) : bv k i = Lv k := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_neg (by omega)]

theorem bv_j0 : bv k (j0 k) = 0 := by simp [bv, j0]

variable (k) in
def s0 : MESState (NV k) (Fin (KK k + 3)) := ⟨pre k, bv k⟩

variable (k) in
def r1 (i : Fin (NV k)) : ℝ :=
  if i.val < 1 then 0 else if i.val < k + 2 then (k : ℝ) * ((k : ℝ) + 2)
  else if i.val < 2 * k + 3 then 0 else Lv k

variable (k) in
def s1 : MESState (NV k) (Fin (KK k + 3)) := ⟨fin3 k, r1 k⟩

theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset k, c = ((k : ℝ) + 1) * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul]; push_cast; ring

theorem rho_cE : 1 / ((k : ℝ) + 1) * (((k : ℝ) + 1) * Lv k) = Lv k := by
  field_simp

theorem rate_E : MESRate (I hk) (I hk).cost (s0 k) (pE k) (1 / ((k : ℝ) + 1)) := by
  refine ⟨by positivity, ?_⟩
  rw [supp_E]
  simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => Lv k) (fun i hi => by
    rw [bv_M i hi, cE, rho_cE, min_self]), sum_M_const, cE]

theorem rate_E_ge (σ : ℝ) (h : MESRate (I hk) (I hk).cost (s0 k) (pE k) σ) :
    1 / ((k : ℝ) + 1) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E] at hsum
  have hle : ∑ i ∈ Mset k, min ((s0 k).remaining i) (σ * (I hk).cost (pE k)) ≤
      ∑ _i ∈ Mset k, σ * (I hk).cost (pE k) := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, sum_M_const] at hle
  have hc := (I hk).cost_pos (pE k)
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_iff₀ hk1]
  nlinarith

theorem rate_p_ge (p : Fin (KK k + 3)) (hp : 3 ≤ p.val) (σ : ℝ)
    (h : MESRate (I hk) (I hk).cost (s0 k) p σ) : 1 / ((k : ℝ) + 1) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_p hk p hp, H_eq, Finset.sum_insert j0_notin, cP hk p hp] at hsum
  have h0 : min ((s0 k).remaining (j0 k)) (σ * ((k : ℝ) + 1) ^ 2) ≤ 0 := by
    simp only [s0]; rw [bv_j0]; exact min_le_left _ _
  have hle : ∑ i ∈ Mset k, min ((s0 k).remaining i) (σ * ((k : ℝ) + 1) ^ 2) ≤
      ∑ _i ∈ Mset k, σ * ((k : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_iff₀ hk1]
  have h5 : ((k : ℝ) + 1) ^ 2 * 1 ≤ ((k : ℝ) + 1) ^ 2 * (σ * ((k : ℝ) + 1)) := by
    have : ((k : ℝ) + 1) * (σ * ((k : ℝ) + 1) ^ 2) = ((k : ℝ) + 1) ^ 2 * (σ * ((k : ℝ) + 1)) := by
      ring
    linarith
  have := le_of_mul_le_mul_left h5 (by positivity)
  linarith

theorem funds_E : SupporterFunds (I hk) (s0 k) (pE k) = ((k : ℝ) + 1) * Lv k := by
  unfold SupporterFunds; rw [supp_E]; simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => Lv k) (fun i hi => bv_M i hi), sum_M_const]

theorem select1 : MESSelectsLarge (I hk) (I hk).cost (s0 k) (pE k) (1 / ((k : ℝ) + 1)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨⟨⟨by simp [s0, pre, pE], by rw [funds_E, cE]⟩, ⟨rate_E hk, fun σ h => rate_E_ge hk σ h⟩,
    fun q σ hq hσ => ?_⟩, fun q σ hq _ _ => ?_⟩
  · have hq1 := hq.1
    simp only [s0, pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq1
    by_cases h2 : q.val = 2
    · have : q = pE k := Fin.ext h2
      subst this
      exact rate_E_ge hk σ hσ.1
    · exact rate_p_ge hk q (by omega) σ hσ.1
  · have hq1 := hq.1
    simp only [s0, pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq1
    by_cases h2 : q.val = 2
    · have : q = pE k := Fin.ext h2
      rw [this]
    · rw [cP hk q (by omega), cE, Lv]
      have h3 : (1 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 2) := by nlinarith
      have h4 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) * ((k : ℝ) + 2) - 1) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith

theorem next1 : s1 k = mesNext (I hk) (I hk).cost (s0 k) (pE k) (1 / ((k : ℝ) + 1)) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext p
    simp only [fin3, pre, pE, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.val_mk]
    omega
  · funext i
    rw [supp_E]
    by_cases hi : i ∈ Mset k
    · rw [if_pos hi, bv_M i hi, cE, rho_cE, min_self, sub_self]
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1; rw [if_neg (by omega), if_neg (by omega), if_pos hi.2]
    · rw [if_neg hi]
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1 bv
      split_ifs <;> first | rfl | omega

theorem terminal : MESTerminal (I hk) (s1 k) := by
  intro p hp
  simp only [s1, fin3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
  unfold SupporterFunds
  rw [supp_p hk p (by omega), cP hk p (by omega)]
  simp only [s1]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; split_ifs <;> first | rfl | omega)]
  positivity

theorem mes : IsLargeTieMESOutcome (I hk) (I hk).cost (pre k) (bv k) (fin3 k) :=
  ⟨s1 k, LargeTieMESRun.step (s0 k) (s1 k) (s1 k) (pE k) _ (select1 hk) (next1 hk)
    (LargeTieMESRun.refl _), terminal hk, rfl⟩

/-! ### The violation: group `N' = {j} ∪ members`, `T = {p_t}`. -/

theorem KK_cast : ((KK k : ℕ) : ℝ) = (k : ℝ) ^ 2 + 3 * (k : ℝ) := by
  unfold KK; push_cast; ring

theorem costQ : costSet (I hk) (Qset k) = ((k : ℝ) ^ 2 + 3 * (k : ℝ)) * ((k : ℝ) + 1) ^ 2 := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => ((k : ℝ) + 1) ^ 2) (fun p hp => by
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact cP hk p hp.1), Finset.sum_const, card_Q, nsmul_eq_mul, KK_cast]

theorem hQ : Qset k ⊆ commonApproved (I hk) (Hset k) := by
  intro p hp
  simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [commonApproved, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [mem_appr]; omega

theorem cohesive : IsCohesive (I hk) (αA k) (Hset k) (Qset k) := by
  have hk0 := kpos_of hk
  refine ⟨⟨j0 k, by simp [Hset, j0]⟩, hQ hk, ?_⟩
  rw [costQ, card_H, mul_comm (αA k), mul_assoc, αA_mul, NV_cast]
  have hNpos : (0 : ℝ) < 2 * (k : ℝ) + 3 + Zr k := by unfold Zr; positivity
  rw [le_div_iff₀ hNpos]
  unfold Zr Lv
  push_cast
  have key : ((k : ℝ) + 2) * (((k : ℝ) + 2 + ((k : ℝ) + 3) * ((k : ℝ) + 1) ^ 2) *
      ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) -
      ((k : ℝ) ^ 2 + 3 * (k : ℝ)) * ((k : ℝ) + 1) ^ 2 *
        (2 * (k : ℝ) + 3 + ((k : ℝ) + 3) * ((k : ℝ) + 1) ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by ring
  have : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  nlinarith

theorem sat_H (i : Fin (NV k)) (hi : i ∈ Hset k) :
    costSatisfaction (I hk) i (fin3 k) = (k : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) ^ 2 := by
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < 1
  · have : fin3 k ∩ (I hk).approvals i = pre k := by
      ext p; simp only [Finset.mem_inter, pre, fin3, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_appr]; omega
    rw [this, costSet_pre, BG]; ring
  · have : fin3 k ∩ (I hk).approvals i = {pE k} := by
      ext p; simp only [Finset.mem_inter, fin3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, pE, Fin.ext_iff, Fin.val_mk]
      rw [mem_appr]; omega
    rw [this, costSet, Finset.sum_singleton, cE, Lv]; ring

theorem not_ejrk : ¬ EJRk (I hk) (αA k) k (fin3 k) := by
  intro h
  rcases h _ _ (cohesive hk) with h1 | ⟨i, hi, Q, hQs, hQk, hlt⟩
  · have hint : Qset k ∩ fin3 k = ∅ := by
      ext p; simp only [Qset, fin3, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]; omega
    rw [hint, card_Q] at h1
    simp only [Finset.card_empty, Nat.cast_zero] at h1
    have : k ≤ KK k := by unfold KK; omega
    omega
  · have hQc : costSet (I hk) Q ≤ (k : ℝ) * ((k : ℝ) + 1) ^ 2 := by
      have hle : ∀ a ∈ Q, (I hk).cost a = ((k : ℝ) + 1) ^ 2 := by
        intro a ha
        have := hQs ha
        rw [Finset.mem_sdiff] at this
        have h3 : 3 ≤ a.val := by
          have := this.2
          simp only [fin3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        exact cP hk a h3
      unfold costSet
      rw [Finset.sum_congr rfl hle, Finset.sum_const, nsmul_eq_mul]
      have : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    rw [costQ, sat_H hk i hi] at hlt
    nlinarith


/-! ### Standard Greedy / arbitrary-tie MES, and the minimum voter budget share. -/

theorem largeTieGreedy_std {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (J : Instance n P) (B : ℝ) (S T : Finset P) (h : LargeTieGreedyRun J B S T) :
    GreedyRun J B .standard S T := by
  induction h with
  | stop S hstop => exact GreedyRun.stop S hstop
  | step S T p hlarge _ ih => exact GreedyRun.step_standard S T p rfl hlarge.1 ih

theorem largeTieMES_run {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (J : Instance n P) (μ : P → ℝ) (s u : MESState n P) (h : LargeTieMESRun J μ s u) :
    MESRun J μ s u := by
  induction h with
  | refl s => exact MESRun.refl s
  | step s t u p ρ hsel ht _ ih => exact MESRun.step s t u p ρ hsel.1 ht ih

theorem greedy_std : IsGreedyOutcome (I hk) .standard (BG k) ∅ (pre k) :=
  largeTieGreedy_std _ _ _ _ (greedy hk)

theorem mes_std : IsCostMESOutcome (I hk) (pre k) (bv k) (fin3 k) := by
  obtain ⟨s, hrun, hterm, hch⟩ := mes hk
  exact ⟨s, largeTieMES_run _ _ _ _ hrun, hterm, hch⟩

variable (k) in
def αE : ℝ := Lv k * ((NV k : ℕ) : ℝ) / bud k

theorem endow (i : Fin (NV k)) : equalSplitPayment (I hk) (pre k) i + bv k i = Lv k := by
  rw [es_val]; unfold πv bv Lv; split_ifs <;> ring

theorem minshare : IsMinimumVoterBudgetShare (I hk) (equalSplitPayment (I hk) (pre k)) (bv k)
    (αE k) :=
  ⟨Lv k, ⟨fun i => (endow hk i).ge, ⟨j0 k, endow hk _⟩⟩, by rw [αE, budget_eq]⟩

theorem cohesiveE (θ : ℝ) (hθ : 1 - 1 / ((k : ℝ) + 2) ^ 2 ≤ θ) :
    IsCohesive (I hk) (θ * αE k) (Hset k) (Qset k) := by
  have hk0 := kpos_of hk
  refine ⟨⟨j0 k, by simp [Hset, j0]⟩, hQ hk, ?_⟩
  have hN : (0 : ℝ) < ((NV k : ℕ) : ℝ) := by exact_mod_cast (I hk).n_pos
  have hthr : θ * αE k * ((Hset k).card : ℝ) * (I hk).budget / ((NV k : ℕ) : ℝ) =
      θ * (((k : ℝ) + 2) * Lv k) := by
    rw [card_H, budget_eq, αE]
    have := bud_pos hk
    push_cast
    field_simp
  rw [hthr, costQ]
  have h2 : (0 : ℝ) < ((k : ℝ) + 2) ^ 2 := by positivity
  have h1 : ((k : ℝ) ^ 2 + 3 * (k : ℝ)) * ((k : ℝ) + 1) ^ 2 =
      (1 - 1 / ((k : ℝ) + 2) ^ 2) * (((k : ℝ) + 2) * Lv k) := by
    unfold Lv; field_simp; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right hθ (by have := Lv_pos hk; positivity)

theorem not_ejrkE (θ : ℝ) (hθ : 1 - 1 / ((k : ℝ) + 2) ^ 2 ≤ θ) :
    ¬ EJRk (I hk) (θ * αE k) k (fin3 k) := by
  intro h
  rcases h _ _ (cohesiveE hk θ hθ) with h1 | ⟨i, hi, Q, hQs, hQk, hlt⟩
  · have hint : Qset k ∩ fin3 k = ∅ := by
      ext p; simp only [Qset, fin3, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]; omega
    rw [hint, card_Q] at h1
    simp only [Finset.card_empty, Nat.cast_zero] at h1
    have : k ≤ KK k := by unfold KK; omega
    omega
  · have hQc : costSet (I hk) Q ≤ (k : ℝ) * ((k : ℝ) + 1) ^ 2 := by
      have hle : ∀ a ∈ Q, (I hk).cost a = ((k : ℝ) + 1) ^ 2 := by
        intro a ha
        have := hQs ha
        rw [Finset.mem_sdiff] at this
        have h3 : 3 ≤ a.val := by
          have := this.2
          simp only [fin3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        exact cP hk a h3
      unfold costSet
      rw [Finset.sum_congr rfl hle, Finset.sum_const, nsmul_eq_mul]
      have : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    rw [costQ, sat_H hk i hi] at hlt
    nlinarith

end ESGM

end MixedPB

open MixedPB in
theorem solution (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) (hθ : 1 - 1 / ((k : ℝ) + 2) ^ 2 ≤ θ) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G α αE : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ IsGreedyOutcome I .standard B_G ∅ P₀ ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsMinimumVoterBudgetShare I π b αE ∧
      IsCostMESOutcome I P₀ b Pstar ∧ ¬ EJRk I (θ * αE) k Pstar := by
  have hk0 : 0 < k := hk
  have hkR := ESGM.kpos_of hk0
  have hBG : 0 < ESGM.BG k := by unfold ESGM.BG; positivity
  exact ⟨ESGM.NV k, ESGM.KK k + 3, ESGM.I hk0, ESGM.BG k, ESGM.αA k, ESGM.αE k, ESGM.pre k,
    ESGM.fin3 k, equalSplitPayment (ESGM.I hk0) (ESGM.pre k), ESGM.bv k, hBG, ESGM.greedy_std hk0,
    rfl, ESGM.profile hk0, ESGM.minshare hk0, ESGM.mes_std hk0, ESGM.not_ejrkE hk0 θ hθ⟩
