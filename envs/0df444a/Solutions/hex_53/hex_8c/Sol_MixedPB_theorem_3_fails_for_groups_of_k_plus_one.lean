-- Prove2me | solution 1 for MixedPB.theorem_3_fails_for_groups_of_k_plus_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:18:56.184284+00:00
-- url     : https://prove2.me/submissions/3dc0f84a-1b83-42b4-baa9-66d6e2fa92e1

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace T3K1

/-! Parametric family (`k ≥ 1`), `C = (k+1)³`, `L = kC`.  Voters `Fin (3k+2)`: `0 = j`,
members `[1, k+1)`, `o = k+1`, `G`-outsiders `[k+2, 2k+2)`, `F`-outsiders `[2k+2, 3k+2)`.
Projects `Fin (k+4)`: `0 = F` (cost `(k+1)(L-k-q)`, approved by `j` and the `F`-outsiders),
`1 = q` (cost `C-(k+1)`, approved by `j`), `2 = G` (cost `(k+1)(L-k³)`, approved by `o` and the
`G`-outsiders), `3 = E` (cost `k²C`, approved by the members and `o`), and `p_t` (`4 ≤ t`,
cost `C`, approved by `j` and the members). -/

variable (k : ℕ)

def appr (i : Fin (3 * k + 2)) : Finset (Fin (k + 4)) :=
  Finset.univ.filter fun p =>
    (i.val < 1 ∧ (p.val < 2 ∨ 4 ≤ p.val)) ∨ (1 ≤ i.val ∧ i.val < k + 1 ∧ 3 ≤ p.val) ∨
      (k + 1 ≤ i.val ∧ i.val < k + 2 ∧ (p.val = 2 ∨ p.val = 3)) ∨
      (k + 2 ≤ i.val ∧ i.val < 2 * k + 2 ∧ p.val = 2) ∨
      (2 * k + 2 ≤ i.val ∧ i.val < 3 * k + 2 ∧ p.val = 0)

def Cc : ℝ := ((k : ℝ) + 1) ^ 3
def Lv : ℝ := (k : ℝ) * Cc k
def qv : ℝ := Cc k - ((k : ℝ) + 1)
def Fv : ℝ := ((k : ℝ) + 1) * (Lv k - k - qv k)
def Gv : ℝ := ((k : ℝ) + 1) * (Lv k - (k : ℝ) ^ 3)
def Ev : ℝ := (k : ℝ) ^ 2 * Cc k

def cst (p : Fin (k + 4)) : ℝ :=
  if p.val = 0 then Fv k else if p.val = 1 then qv k else if p.val = 2 then Gv k
  else if p.val = 3 then Ev k else Cc k

def bud : ℝ := Fv k + qv k + Gv k + (k + k * Lv k + ((k : ℝ) + 1) * (k : ℝ) ^ 3 + k * (k + qv k))

variable {k}

theorem kR (hk : 0 < k) : (1 : ℝ) ≤ k := by exact_mod_cast hk

theorem Cc_gt (hk : 0 < k) : (k : ℝ) ^ 3 + k < Cc k := by
  have := kR hk; unfold Cc; nlinarith [sq_nonneg (k : ℝ)]

theorem qv_pos (hk : 0 < k) : 0 < qv k := by
  have := kR hk; unfold qv Cc; nlinarith [sq_nonneg (k : ℝ)]
theorem qv_lt (hk : 0 < k) : qv k < Cc k := by have := kR hk; unfold qv; linarith
theorem Fv_pos (hk : 0 < k) : 0 < Fv k := by
  have h1 := kR hk
  have h : Lv k - k - qv k = ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 3 + 1 := by unfold Lv qv Cc; ring
  unfold Fv; rw [h]
  have : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 3 := mul_nonneg (by linarith) (by positivity)
  positivity
theorem Gv_pos (hk : 0 < k) : 0 < Gv k := by
  have h1 := kR hk; have h2 := Cc_gt hk
  have h3 : 0 < Cc k := by unfold Cc; positivity
  have h4 : Cc k ≤ (k : ℝ) * Cc k := by nlinarith
  have h5 : 0 < Lv k - (k : ℝ) ^ 3 := by unfold Lv; linarith
  unfold Gv; positivity
theorem Ev_pos (hk : 0 < k) : 0 < Ev k := by
  have := kR hk; unfold Ev Cc; positivity
theorem Cc_pos : 0 < Cc k := by unfold Cc; positivity

def I (hk : 0 < k) : Instance (3 * k + 2) (Fin (k + 4)) where
  budget := bud k
  approvals := appr k
  cost := cst k
  n_pos := by omega
  budget_pos := by
    have := Fv_pos hk; have := qv_pos hk; have := Gv_pos hk; have := kR hk
    have : 0 < Lv k := by unfold Lv; have := (Cc_pos (k := k)); positivity
    unfold bud; positivity
  cost_pos := fun p => by
    unfold cst
    split_ifs
    · exact Fv_pos hk
    · exact qv_pos hk
    · exact Gv_pos hk
    · exact Ev_pos hk
    · exact Cc_pos
  support_nonempty := fun p => by
    by_cases h2 : p.val = 2
    · exact ⟨⟨k + 1, by omega⟩, by simp [appr]; omega⟩
    by_cases h3 : p.val = 3
    · exact ⟨⟨k + 1, by omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨0, by omega⟩, by simp [appr]; omega⟩

/-! ### Sets. -/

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

variable (k) in
def Jset : Finset (Fin (3 * k + 2)) := Finset.univ.filter fun i => i.val < 1
variable (k) in
def Mset : Finset (Fin (3 * k + 2)) := Finset.univ.filter fun i => 1 ≤ i.val ∧ i.val < k + 1
variable (k) in
def Eset : Finset (Fin (3 * k + 2)) := Finset.univ.filter fun i => 1 ≤ i.val ∧ i.val < k + 2
variable (k) in
def GOset : Finset (Fin (3 * k + 2)) :=
  Finset.univ.filter fun i => k + 1 ≤ i.val ∧ i.val < 2 * k + 2
variable (k) in
def FOset : Finset (Fin (3 * k + 2)) :=
  Finset.univ.filter fun i => 2 * k + 2 ≤ i.val ∧ i.val < 3 * k + 2
variable (k) in
def Gset : Finset (Fin (3 * k + 2)) := Finset.univ.filter fun i => i.val < k + 1

variable (k) in
def j0 : Fin (3 * k + 2) := ⟨0, by omega⟩
variable (k) in
def ov : Fin (3 * k + 2) := ⟨k + 1, by omega⟩
variable (k) in
def pF : Fin (k + 4) := ⟨0, by omega⟩
variable (k) in
def pq : Fin (k + 4) := ⟨1, by omega⟩
variable (k) in
def pG : Fin (k + 4) := ⟨2, by omega⟩
variable (k) in
def pE : Fin (k + 4) := ⟨3, by omega⟩

variable (k) in
def pre : Finset (Fin (k + 4)) := Finset.univ.filter fun p => p.val < 3
variable (k) in
def fin4 : Finset (Fin (k + 4)) := Finset.univ.filter fun p => p.val < 4
variable (k) in
def Qset : Finset (Fin (k + 4)) := Finset.univ.filter fun p => 4 ≤ p.val ∧ p.val < k + 4

variable (k) in
def BG : ℝ := Fv k + Gv k + qv k

variable (hk : 0 < k)

theorem mem_appr (i : Fin (3 * k + 2)) (p : Fin (k + 4)) :
    p ∈ (I hk).approvals i ↔
      ((i.val < 1 ∧ (p.val < 2 ∨ 4 ≤ p.val)) ∨ (1 ≤ i.val ∧ i.val < k + 1 ∧ 3 ≤ p.val) ∨
      (k + 1 ≤ i.val ∧ i.val < k + 2 ∧ (p.val = 2 ∨ p.val = 3)) ∨
      (k + 2 ≤ i.val ∧ i.val < 2 * k + 2 ∧ p.val = 2) ∨
      (2 * k + 2 ≤ i.val ∧ i.val < 3 * k + 2 ∧ p.val = 0)) := by
  simp [I, appr]

theorem mem_supp (p : Fin (k + 4)) (i : Fin (3 * k + 2)) :
    i ∈ supporters (I hk) p ↔
      ((i.val < 1 ∧ (p.val < 2 ∨ 4 ≤ p.val)) ∨ (1 ≤ i.val ∧ i.val < k + 1 ∧ 3 ≤ p.val) ∨
      (k + 1 ≤ i.val ∧ i.val < k + 2 ∧ (p.val = 2 ∨ p.val = 3)) ∨
      (k + 2 ≤ i.val ∧ i.val < 2 * k + 2 ∧ p.val = 2) ∨
      (2 * k + 2 ≤ i.val ∧ i.val < 3 * k + 2 ∧ p.val = 0)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr hk i p

theorem cost_eq (p : Fin (k + 4)) : (I hk).cost p = cst k p := rfl
theorem budget_eq : (I hk).budget = bud k := rfl

theorem card_J : (Jset k).card = 1 := card_filter_lt _ _ (by omega)
theorem card_M : (Mset k).card = k := by
  rw [Mset, card_filter_Ico _ _ _ (by omega)]; omega
theorem card_E : (Eset k).card = k + 1 := by
  rw [Eset, card_filter_Ico _ _ _ (by omega)]; omega
theorem card_GO : (GOset k).card = k + 1 := by
  rw [GOset, card_filter_Ico _ _ _ (by omega)]; omega
theorem card_FO : (FOset k).card = k := by
  rw [FOset, card_filter_Ico _ _ _ le_rfl]; omega
theorem card_G : (Gset k).card = k + 1 := card_filter_lt _ _ (by omega)
theorem card_Q : (Qset k).card = k := by
  rw [Qset, card_filter_Ico _ _ _ le_rfl]; omega



theorem supp_F : supporters (I hk) (pF k) = Jset k ∪ FOset k := by
  ext i; rw [mem_supp]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
theorem supp_q : supporters (I hk) (pq k) = Jset k := by
  ext i; rw [mem_supp]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
theorem supp_G : supporters (I hk) (pG k) = GOset k := by
  ext i; rw [mem_supp]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
theorem supp_E : supporters (I hk) (pE k) = Eset k := by
  ext i; rw [mem_supp]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
theorem supp_p (p : Fin (k + 4)) (hp : 4 ≤ p.val) : supporters (I hk) p = Gset k := by
  ext i; rw [mem_supp]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
theorem E_eq : Eset k = insert (ov k) (Mset k) := by
  ext i; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
theorem G_eq : Gset k = insert (j0 k) (Mset k) := by
  ext i; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
theorem ov_notin : ov k ∉ Mset k := by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
theorem j0_notin : j0 k ∉ Mset k := by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega

theorem card_F : (supporters (I hk) (pF k)).card = k + 1 := by
  rw [supp_F, Finset.card_union_of_disjoint, card_J, card_FO]
  · omega
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Jset, FOset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

theorem supp_card_le (p : Fin (k + 4)) : (supporters (I hk) p).card ≤ k + 1 := by
  by_cases h0 : p.val = 0
  · rw [show p = pF k from Fin.ext h0, card_F]
  by_cases h1 : p.val = 1
  · rw [show p = pq k from Fin.ext h1, supp_q, card_J]; omega
  by_cases h2 : p.val = 2
  · rw [show p = pG k from Fin.ext h2, supp_G, card_GO]
  by_cases h3 : p.val = 3
  · rw [show p = pE k from Fin.ext h3, supp_E, card_E]
  rw [supp_p hk p (by omega), card_G]

theorem cF : (I hk).cost (pF k) = Fv k := by simp [cost_eq, cst, pF]
theorem cq : (I hk).cost (pq k) = qv k := by simp [cost_eq, cst, pq]
theorem cG : (I hk).cost (pG k) = Gv k := by simp [cost_eq, cst, pG]
theorem cE : (I hk).cost (pE k) = Ev k := by simp [cost_eq, cst, pE]
theorem cP (p : Fin (k + 4)) (hp : 4 ≤ p.val) : (I hk).cost p = Cc k := by
  simp only [cost_eq, cst]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem pre_eq : pre k = insert (pq k) (insert (pG k) {pF k}) := by
  ext p; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega

theorem costSet_pre : costSet (I hk) (pre k) = Fv k + Gv k + qv k := by
  rw [pre_eq, costSet, Finset.sum_insert (by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega), Finset.sum_insert (by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega),
    Finset.sum_singleton, cF, cq, cG]; ring

/-! ### Greedy (standard): `F`, `G` (tied with `E` and the `p_t` at support `k+1`), then `q`. -/

theorem greedy : IsGreedyOutcome (I hk) .standard (BG k) ∅ (pre k) := by
  have hF := Fv_pos hk; have hG := Gv_pos hk; have hq := qv_pos hk
  refine GreedyRun.step_standard _ _ (pF k) rfl
    ⟨⟨Finset.notMem_empty _, by simp only [costSet, Finset.sum_empty, cF, BG]; linarith⟩,
      fun q _ => by rw [card_F]; exact supp_card_le hk q⟩ ?_
  have hc1 : costSet (I hk) (insert (pF k) ∅) = Fv k := by
    simp [costSet, cF]
  refine GreedyRun.step_standard _ _ (pG k) rfl
    ⟨⟨by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega, by rw [hc1, cG, BG]; linarith⟩,
      fun q _ => by rw [supp_G, card_GO]; exact supp_card_le hk q⟩ ?_
  have hc2 : costSet (I hk) (insert (pG k) (insert (pF k) ∅)) = Fv k + Gv k := by
    rw [costSet, Finset.sum_insert (by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega)]; simp [cF, cG]; ring
  have h3 : insert (pq k) (insert (pG k) (insert (pF k) (∅ : Finset (Fin (k + 4))))) = pre k := by
    rw [pre_eq]; rfl
  refine GreedyRun.step_standard _ _ (pq k) rfl
    ⟨⟨by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega, by rw [hc2, cq, BG]⟩, fun q hq' => ?_⟩ ?_
  · have hq1 := hq'.1
    have hq2 := hq'.2
    rw [hc2, BG] at hq2
    have hc : (I hk).cost q ≤ qv k := by linarith
    have hq0 : q.val ≠ 0 := fun h => hq1 (by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega)
    have hq2' : q.val ≠ 2 := fun h => hq1 (by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega)
    have hqv : q.val = 1 := by
      by_contra hne
      by_cases h3 : q.val = 3
      · rw [show q = pE k from Fin.ext h3, cE] at hc
        have := kR hk; have := qv_lt hk
        have : Cc k ≤ Ev k := by
          unfold Ev
          have hc0 := (Cc_pos (k := k))
          have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hk2 hc0.le]
        linarith
      · rw [cP hk q (by omega)] at hc
        linarith [qv_lt hk]
    rw [show q = pq k from Fin.ext hqv]
  · rw [h3]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    have := (I hk).cost_pos p
    simp only [BG]; linarith

/-! ### Four-piece sums over `Fin N`. -/

theorem sum_four (N a b : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ N) (w x y z : ℝ) :
    ∑ i : Fin N, (if i.val < 1 then w else if i.val < a then x else if i.val < b then y else z) =
      w + ((a : ℝ) - 1) * x + ((b : ℝ) - a) * y + ((N : ℝ) - b) * z := by
  have hf := Fin.sum_univ_eq_sum_range
    (fun m => if m < 1 then w else if m < a then x else if m < b then y else z) N
  rw [hf, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 1 by omega)
    (show 1 ≤ N by omega), ← Finset.sum_Ico_consecutive _ h1 (h2.trans h3),
    ← Finset.sum_Ico_consecutive _ h2 h3]
  have e1 : ∑ m ∈ Finset.Ico 0 1,
      (if m < 1 then w else if m < a then x else if m < b then y else z) = w := by simp
  have e2 : ∑ m ∈ Finset.Ico 1 a,
      (if m < 1 then w else if m < a then x else if m < b then y else z) = ((a : ℝ) - 1) * x := by
    rw [Finset.sum_congr rfl (g := fun _ => x) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1]; simp
  have e3 : ∑ m ∈ Finset.Ico a b,
      (if m < 1 then w else if m < a then x else if m < b then y else z) = ((b : ℝ) - a) * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_neg (by omega), if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h2]
  have e4 : ∑ m ∈ Finset.Ico b N,
      (if m < 1 then w else if m < a then x else if m < b then y else z) = ((N : ℝ) - b) * z := by
    rw [Finset.sum_congr rfl (g := fun _ => z) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h3]
  rw [e1, e2, e3, e4]; ring


/-! ### Equal-Split and rebalancing (water level `L = kC`). -/

theorem pq_ne_pF : pq k ≠ pF k := by simp [pq, pF, Fin.ext_iff]

variable (k) in
def πv (i : Fin (3 * k + 2)) : ℝ :=
  if i.val < 1 then Lv k - k else if i.val < k + 1 then 0
  else if i.val < 2 * k + 2 then Lv k - (k : ℝ) ^ 3 else Lv k - k - qv k

theorem es_val : equalSplitPayment (I hk) (pre k) = πv k := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  funext i
  unfold equalSplitPayment πv
  by_cases h1 : i.val < 1
  · have : pre k ∩ (I hk).approvals i = {pq k, pF k} := by
      ext p; rw [Finset.mem_inter, mem_appr]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
    rw [this, if_pos h1, Finset.sum_pair pq_ne_pF, card_F, supp_q, card_J, cF, cq]
    push_cast; unfold Fv; field_simp; ring
  by_cases h2 : i.val < k + 1
  · have : pre k ∩ (I hk).approvals i = ∅ := by
      ext p; rw [Finset.mem_inter, mem_appr]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; simp only [iff_false]; omega
    rw [this, if_neg h1, if_pos h2, Finset.sum_empty]
  by_cases h3 : i.val < 2 * k + 2
  · have : pre k ∩ (I hk).approvals i = {pG k} := by
      ext p; rw [Finset.mem_inter, mem_appr]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
    rw [this, if_neg h1, if_neg h2, if_pos h3, Finset.sum_singleton, supp_G, card_GO, cG]
    push_cast; unfold Gv; field_simp
  · have : pre k ∩ (I hk).approvals i = {pF k} := by
      ext p; rw [Finset.mem_inter, mem_appr]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
    rw [this, if_neg h1, if_neg h2, if_neg h3, Finset.sum_singleton, card_F, cF]
    push_cast; unfold Fv; field_simp

variable (k) in
def bv (i : Fin (3 * k + 2)) : ℝ :=
  if i.val < 1 then (k : ℝ) else if i.val < k + 1 then Lv k
  else if i.val < 2 * k + 2 then (k : ℝ) ^ 3 else k + qv k

theorem bv_nonneg (h0 : 0 < k) (i : Fin (3 * k + 2)) : 0 ≤ bv k i := by
  have := qv_pos h0; have : 0 ≤ Lv k := by unfold Lv; have := (Cc_pos (k := k)); positivity
  unfold bv; split_ifs <;> positivity

variable (k) in
def αA : ℝ := (∑ i, bv k i) / bud k

variable (k) in
def αE : ℝ := Lv k * ((3 * k + 2 : ℕ) : ℝ) / bud k

theorem bud_pos {m : ℕ} (hm : 0 < m) : 0 < bud m := (I hm).budget_pos

theorem Lv_ge (h0 : 0 < k) : (k : ℝ) ^ 3 + (k : ℝ) ^ 2 ≤ Lv k := by
  have := kR h0; unfold Lv Cc; nlinarith [sq_nonneg (k : ℝ), mul_pos (by linarith : (0:ℝ) < k) (by linarith : (0:ℝ) < k)]

theorem water : IsRebalanced (I hk) (αA k) (equalSplitPayment (I hk) (pre k)) (bv k) ∧
    IsMinimumEndowment (equalSplitPayment (I hk) (pre k)) (bv k) (Lv k) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq := qv_pos hk
  have hL := Lv_ge hk
  apply rebalancing_water_filling_is_optimal
  · intro i
    rw [es_val]
    unfold bv πv
    split_ifs
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by nlinarith)]; ring
    · rw [max_eq_right (by nlinarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  · rw [αA, budget_eq, div_mul_cancel₀ _ (bud_pos hk).ne']
  · exact ⟨j0 k, by rw [es_val]; simp [πv, j0] <;> linarith⟩

theorem profile : IsPreallocationProfile (I hk) (pre k) (αA k)
    (equalSplitPayment (I hk) (pre k)) (bv k) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL := Lv_ge hk
  have hF := Fv_pos hk
  have hFL : 0 < Lv k - k - qv k := by
    unfold Fv at hF; have : (0:ℝ) < k + 1 := by positivity
    exact pos_of_mul_pos_right hF this.le
  refine ⟨?_, ⟨fun i => ?_, ?_⟩, (water hk).1⟩
  · unfold αA; have := bud_pos hk
    exact div_nonneg (Finset.sum_nonneg fun i _ => bv_nonneg hk i) this.le
  · have hLk : (k : ℝ) ≤ Lv k := by
      unfold Lv; have := Cc_gt hk; have := kR hk; nlinarith [sq_nonneg (k : ℝ)]
    rw [es_val]; unfold πv; split_ifs <;> nlinarith
  · rw [es_val, costSet_pre]
    unfold πv
    rw [sum_four (3 * k + 2) (k + 1) (2 * k + 2) (by omega) (by omega) (by omega)]
    unfold Fv Gv
    push_cast
    apply le_of_eq; ring

theorem minshare : IsMinimumVoterBudgetShare (I hk) (equalSplitPayment (I hk) (pre k)) (bv k)
    (αE k) := ⟨_, (water hk).2, rfl⟩

/-! ### MES: buys `E` at rate `ρ = (C - k)/(kC)` (tied with the `p_t`). -/

variable (k) in
def ρ : ℝ := (Cc k - k) / ((k : ℝ) * Cc k)

theorem rho_E (h0 : 0 < k) : ρ k * Ev k = (k : ℝ) * Cc k - (k : ℝ) ^ 2 := by
  have := kR h0; have := (Cc_pos (k := k))
  unfold ρ Ev; field_simp
  try ring

theorem bv_M (i : Fin (3 * k + 2)) (hi : i ∈ Mset k) : bv k i = Lv k := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_pos hi.2]
theorem bv_o : bv k (ov k) = (k : ℝ) ^ 3 := by
  unfold bv ov; rw [if_neg (by simp), if_neg (by simp), if_pos (by simp; omega)]
theorem bv_j0 : bv k (j0 k) = k := by simp [bv, j0]

variable (k) in
def s0 : MESState (3 * k + 2) (Fin (k + 4)) := ⟨pre k, bv k⟩

variable (k) in
def r1 (i : Fin (3 * k + 2)) : ℝ :=
  if i.val < 1 then (k : ℝ) else if i.val < k + 1 then (k : ℝ) ^ 2 else if i.val < k + 2 then 0
  else if i.val < 2 * k + 2 then (k : ℝ) ^ 3 else k + qv k

variable (k) in
def s1 : MESState (3 * k + 2) (Fin (k + 4)) := ⟨fin4 k, r1 k⟩

theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset k, c = (k : ℝ) * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul]

theorem min_M (h0 : 0 < k) : min (Lv k) ((k : ℝ) * Cc k - (k : ℝ) ^ 2) = (k : ℝ) * Cc k - (k : ℝ) ^ 2 := by
  apply min_eq_right; unfold Lv; nlinarith [kR h0]
theorem min_o (h0 : 0 < k) : min ((k : ℝ) ^ 3) ((k : ℝ) * Cc k - (k : ℝ) ^ 2) = (k : ℝ) ^ 3 := by
  apply min_eq_left; have := Lv_ge h0; unfold Lv at this; linarith

theorem rate_E : MESRate (I hk) (I hk).cost (s0 k) (pE k) (ρ k) := by
  have := kR hk; have := (Cc_pos (k := k))
  refine ⟨?_, ?_⟩
  · unfold ρ; have := Cc_gt hk; have : (0:ℝ) ≤ (k:ℝ)^3 := by positivity
    apply div_nonneg <;> nlinarith
  rw [supp_E, E_eq, Finset.sum_insert ov_notin, cE, rho_E hk]
  simp only [s0]
  rw [bv_o, min_o hk, Finset.sum_congr rfl (g := fun _ => (k : ℝ) * Cc k - (k : ℝ) ^ 2)
    (fun i hi => by rw [bv_M i hi, min_M hk]), sum_M_const]
  unfold Ev; ring

theorem rho_le (h0 : 0 < k) (σ : ℝ) (h : Cc k ≤ k + σ * ((k : ℝ) * Cc k)) : ρ k ≤ σ := by
  have := kR h0; have := (Cc_pos (k := k))
  unfold ρ; rw [div_le_iff₀ (by positivity)]; linarith

theorem rate_E_ge (σ : ℝ) (h : MESRate (I hk) (I hk).cost (s0 k) (pE k) σ) : ρ k ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E, E_eq, Finset.sum_insert ov_notin, cE] at hsum
  have h0 : min ((s0 k).remaining (ov k)) (σ * Ev k) ≤ (k : ℝ) ^ 3 := by
    simp only [s0]; rw [bv_o]; exact min_le_left _ _
  have hle : ∑ i ∈ Mset k, min ((s0 k).remaining i) (σ * Ev k) ≤ ∑ _i ∈ Mset k, σ * Ev k :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  have hk1 := kR hk
  have hEv : Ev k ≤ (k : ℝ) ^ 3 + (k : ℝ) * (σ * Ev k) := by linarith
  apply rho_le hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hid : (k : ℝ) ^ 2 * (Cc k - k - σ * ((k : ℝ) * Cc k)) =
      Ev k - (k : ℝ) ^ 3 - (k : ℝ) * (σ * Ev k) := by unfold Ev; ring
  by_contra hcon
  push_neg at hcon
  have : 0 < Cc k - k - σ * ((k : ℝ) * Cc k) := by linarith
  nlinarith [mul_pos hk2 this]

theorem rate_p_ge (p : Fin (k + 4)) (hp : 4 ≤ p.val) (σ : ℝ)
    (h : MESRate (I hk) (I hk).cost (s0 k) p σ) : ρ k ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_p hk p hp, G_eq, Finset.sum_insert j0_notin, cP hk p hp] at hsum
  have h0 : min ((s0 k).remaining (j0 k)) (σ * Cc k) ≤ k := by
    simp only [s0]; rw [bv_j0]; exact min_le_left _ _
  have hle : ∑ i ∈ Mset k, min ((s0 k).remaining i) (σ * Cc k) ≤ ∑ _i ∈ Mset k, σ * Cc k :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  apply rho_le hk
  nlinarith

theorem select1 : MESSelects (I hk) (I hk).cost (s0 k) (pE k) (ρ k) := by
  refine ⟨⟨by simp [s0, pre, pE], ?_⟩, ⟨rate_E hk, fun σ h => rate_E_ge hk σ h⟩,
    fun q σ hq hσ => ?_⟩
  · unfold SupporterFunds
    rw [supp_E, E_eq, Finset.sum_insert ov_notin, cE]
    simp only [s0]
    rw [bv_o, Finset.sum_congr rfl (g := fun _ => Lv k) (fun i hi => bv_M i hi), sum_M_const]
    unfold Ev Lv; nlinarith [kR hk]
  · have hq1 := hq.1
    simp only [s0, pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq1
    by_cases h3 : q.val = 3
    · have : q = pE k := Fin.ext h3
      subst this
      exact rate_E_ge hk σ hσ.1
    · exact rate_p_ge hk q (by omega) σ hσ.1

theorem next1 : s1 k = mesNext (I hk) (I hk).cost (s0 k) (pE k) (ρ k) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext p; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
  · funext i
    rw [supp_E, cE, rho_E hk]
    by_cases hi : i ∈ Eset k
    · rw [if_pos hi]
      simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hm : i.val < k + 1
      · have hiM : i ∈ Mset k := by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
        rw [bv_M i hiM, min_M hk]
        unfold r1 Lv; rw [if_neg (by omega), if_pos hm]; ring
      · have hio : i = ov k := by simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
        subst hio
        rw [bv_o, min_o hk, sub_self]
        unfold r1 ov; rw [if_neg (by simp), if_neg (by simp), if_pos (by simp)]
    · rw [if_neg hi]
      simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1 bv
      split_ifs <;> first | rfl | omega

theorem terminal : MESTerminal (I hk) (s1 k) := by
  intro p hp
  simp only [s1, fin4, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
  unfold SupporterFunds
  rw [supp_p hk p (by omega), cP hk p (by omega), G_eq, Finset.sum_insert j0_notin]
  simp only [s1]
  have hj : r1 k (j0 k) = k := by simp [r1, j0]
  rw [hj, Finset.sum_congr rfl (g := fun _ => (k : ℝ) ^ 2) (fun i hi => by
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; rw [if_neg (by omega), if_pos hi.2]), sum_M_const]
  have := Cc_gt hk
  nlinarith

theorem mes : IsCostMESOutcome (I hk) (pre k) (bv k) (fin4 k) :=
  ⟨s1 k, MESRun.step (s0 k) (s1 k) (s1 k) (pE k) _ (select1 hk) (next1 hk) (MESRun.refl _),
    terminal hk, rfl⟩

/-! ### The violation: group `N' = {j} ∪ members` (`k+1` voters), `Q = {p_t}`. -/

theorem costQ : costSet (I hk) (Qset k) = (k : ℝ) * Cc k := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => Cc k) (fun p hp => by
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact cP hk p hp.1), Finset.sum_const, card_Q, nsmul_eq_mul]

theorem hQ : Qset k ⊆ commonApproved (I hk) (Gset k) \ fin4 k := by
  intro p hp
  simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
  · simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_appr]; omega
  · simp only [fin4, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem violation (i : Fin (3 * k + 2)) (hi : i ∈ Gset k) :
    ¬ (αE k * ((Gset k).card : ℝ) * (I hk).budget / ((3 * k + 2 : ℕ) : ℝ) <
      costSatisfaction (I hk) i (fin4 k) + costSet (I hk) (Qset k)) := by
  have hthr : αE k * ((Gset k).card : ℝ) * (I hk).budget / ((3 * k + 2 : ℕ) : ℝ) =
      ((k : ℝ) + 1) * Lv k := by
    rw [card_G, budget_eq, αE]
    have := bud_pos hk
    push_cast
    field_simp
  rw [hthr, costQ, not_lt]
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < 1
  · have : fin4 k ∩ (I hk).approvals i = {pq k, pF k} := by
      ext p; rw [Finset.mem_inter, mem_appr]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
    rw [this, costSet, Finset.sum_pair pq_ne_pF, cF, cq]
    unfold Fv qv Lv; apply le_of_eq; ring
  · have : fin4 k ∩ (I hk).approvals i = {pE k} := by
      ext p; rw [Finset.mem_inter, mem_appr]; simp only [Jset, Mset, Eset, GOset, FOset, Gset, j0, ov, pF, pq, pG, pE, pre, fin4, Qset, Fin.val_mk, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Fin.ext_iff, true_or, or_true, Finset.notMem_empty, or_false]; omega
    rw [this, costSet, Finset.sum_singleton, cE]
    unfold Ev Lv; apply le_of_eq; ring

end T3K1

end MixedPB

open MixedPB in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ k + 1)
      (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = k),
      ∃ i ∈ N', αE * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + costSet I Q) := by
  intro h
  have hBG : (0 : ℝ) ≤ T3K1.BG k := by
    unfold T3K1.BG; have := T3K1.Fv_pos hk; have := T3K1.Gv_pos hk; have := T3K1.qv_pos hk
    linarith
  obtain ⟨i, hi, hlt⟩ := h (T3K1.I hk) .standard (T3K1.BG k) hBG (T3K1.pre k) (T3K1.fin4 k)
    (T3K1.αA k) (T3K1.αE k) (equalSplitPayment (T3K1.I hk) (T3K1.pre k)) (T3K1.bv k)
    (T3K1.greedy hk) rfl (T3K1.profile hk) (T3K1.minshare hk) (T3K1.mes hk)
    (T3K1.Gset k) ⟨T3K1.j0 k, by simp [T3K1.Gset, T3K1.j0]⟩ (by rw [T3K1.card_G])
    (T3K1.Qset k) (T3K1.hQ hk) T3K1.card_Q
  exact T3K1.violation hk i hi hlt
