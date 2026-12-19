-- Prove2me | solution 1 for MixedPB.greedy_cc_coverage_bound_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:26:38.116675+00:00
-- url     : https://prove2.me/submissions/83ae1f93-c153-40ba-8131-67f230b3da0a

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB Finset

namespace GCCTightK

/-! ### Arithmetic of the layer sizes `u j = k^(k-1-j) (k-1)^j`. -/

def M (k : ℕ) : ℕ := k ^ (k - 1)
def u (k j : ℕ) : ℕ := k ^ (k - 1 - j) * (k - 1) ^ j

lemma u_zero (k : ℕ) : u k 0 = M k := by simp [u, M]

lemma u_pos {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k - 1) : 0 < u k j := by
  unfold u
  apply Nat.mul_pos (Nat.pow_pos (by omega))
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  · exact Nat.pow_pos (by omega)

lemma u_step {k j : ℕ} (hj : j + 1 ≤ k - 1) : k * u k (j + 1) = (k - 1) * u k j := by
  unfold u
  have e : k - 1 - j = (k - 1 - (j + 1)) + 1 := by omega
  rw [e, pow_succ, pow_succ]; ring

lemma u_succ_le {k j : ℕ} (hk : 1 ≤ k) (hj : j + 1 ≤ k - 1) : u k (j + 1) ≤ u k j := by
  have h := u_step hj
  have : k * u k (j + 1) ≤ k * u k j := by
    rw [h]; exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left this (by omega)

lemma u_anti {k i j : ℕ} (hk : 1 ≤ k) (hij : i ≤ j) (hj : j ≤ k - 1) : u k j ≤ u k i := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (u_succ_le hk hj).trans (ih (by omega) (by omega))

lemma u_le_M {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k - 1) : u k j ≤ M k := by
  rw [← u_zero]; exact u_anti hk (Nat.zero_le _) hj

lemma u_diff {k j : ℕ} (hk : 1 ≤ k) (hj : j + 1 ≤ k - 1) :
    k * (u k j - u k (j + 1)) = u k j := by
  rw [Nat.mul_sub, u_step hj]
  have : (k - 1) * u k j + u k j = k * u k j := by
    rw [← Nat.succ_mul]; congr 1; omega
  omega

lemma u_last {k : ℕ} : u k (k - 1) = (k - 1) ^ (k - 1) := by simp [u]

lemma kM {k : ℕ} (hk : 1 ≤ k) : k * M k = k ^ k := by
  unfold M; rw [← pow_succ']; congr 1; omega

lemma last_count {k : ℕ} (hk : 1 ≤ k) : (k - 1) * u k (k - 1) = (k - 1) ^ k := by
  rw [u_last, ← pow_succ']; congr 1; omega

/-! ### Counting over `Fin k × Fin (M k)`. -/

def blk {k : ℕ} (v : Fin (k * M k)) : Fin k := (finProdFinEquiv.symm v).1
def rr {k : ℕ} (v : Fin (k * M k)) : Fin (M k) := (finProdFinEquiv.symm v).2

lemma cnt_prod {k : ℕ} (P : Fin (k * M k) → Prop) [DecidablePred P]
    (Q : Fin k → Prop) (R : Fin (M k) → Prop) [DecidablePred Q] [DecidablePred R]
    (h : ∀ v, P v ↔ Q (blk v) ∧ R (rr v)) :
    #(univ.filter P) = #(univ.filter Q) * #(univ.filter R) := by
  rw [← card_product, ← filter_product, univ_product_univ]
  refine card_equiv finProdFinEquiv.symm (fun v => ?_)
  simp only [mem_filter, mem_univ, true_and]
  exact h v

lemma cntB {k b0 : ℕ} (hb : b0 < k) : #(univ.filter fun b : Fin k => b.val = b0) = 1 := by
  rw [card_eq_one]
  refine ⟨⟨b0, hb⟩, ?_⟩
  ext b; simp [Fin.ext_iff]

lemma cntBne {k : ℕ} (hk : 1 ≤ k) : #(univ.filter fun b : Fin k => ¬ b.val = 0) = k - 1 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun b => b.val = 0)
  rw [cntB (by omega), card_univ, Fintype.card_fin] at h
  omega

lemma cntT {k : ℕ} : #(univ.filter fun _ : Fin k => True) = k := by simp

lemma cntR {m a : ℕ} (ha : a ≤ m) : #(univ.filter fun r : Fin m => r.val < a) = a := by
  rw [Fin.card_filter_val_lt]; omega

lemma cntI {m a c : ℕ} (hac : a ≤ c) (hc : c ≤ m) :
    #(univ.filter fun r : Fin m => a ≤ r.val ∧ r.val < c) = c - a := by
  have h := card_filter_add_card_filter_not (s := univ.filter fun r : Fin m => r.val < c)
    (fun r => r.val < a)
  rw [filter_filter, filter_filter, cntR hc] at h
  have e1 : (univ.filter fun r : Fin m => r.val < c ∧ r.val < a) =
      univ.filter fun r : Fin m => r.val < a := by
    ext r; simp only [mem_filter, mem_univ, true_and]; omega
  have e2 : (univ.filter fun r : Fin m => r.val < c ∧ ¬ r.val < a) =
      univ.filter fun r : Fin m => a ≤ r.val ∧ r.val < c := by
    ext r; simp only [mem_filter, mem_univ, true_and]; omega
  rw [e1, e2, cntR (hac.trans hc)] at h
  omega


/-! ### The instance. -/

def mem {k : ℕ} (p : Fin (k + k)) (v : Fin (k * M k)) : Bool :=
  if p.val < k then decide ((blk v).val = p.val)
  else if p.val - k < k - 1 then
    decide (u k (p.val - k + 1) ≤ (rr v).val ∧ (rr v).val < u k (p.val - k))
  else decide ((blk v).val = 0 ∧ (rr v).val < u k (k - 1))

lemma mem_block {k : ℕ} {p : Fin (k + k)} (hp : p.val < k) (v : Fin (k * M k)) :
    mem p v = true ↔ (blk v).val = p.val := by simp [mem, hp]
lemma mem_layer {k : ℕ} {p : Fin (k + k)} (hp1 : k ≤ p.val) (hp2 : p.val - k < k - 1)
    (v : Fin (k * M k)) :
    mem p v = true ↔ u k (p.val - k + 1) ≤ (rr v).val ∧ (rr v).val < u k (p.val - k) := by
  simp [mem, hp2, show ¬ p.val < k by omega]
lemma mem_last {k : ℕ} {p : Fin (k + k)} (hp1 : k ≤ p.val) (hp2 : ¬ p.val - k < k - 1)
    (v : Fin (k * M k)) :
    mem p v = true ↔ (blk v).val = 0 ∧ (rr v).val < u k (k - 1) := by
  simp [mem, hp2, show ¬ p.val < k by omega]

def appr {k : ℕ} (v : Fin (k * M k)) : Finset (Fin (k + k)) :=
  univ.filter fun p => mem p v = true

lemma mem_appr {k : ℕ} (p : Fin (k + k)) (v : Fin (k * M k)) : p ∈ appr v ↔ mem p v = true := by
  simp [appr]

lemma M_pos {k : ℕ} (hk : 1 ≤ k) : 0 < M k := Nat.pow_pos (by omega)

def vox {k : ℕ} (b r : ℕ) (hb : b < k) (hr : r < M k) : Fin (k * M k) :=
  finProdFinEquiv (⟨b, hb⟩, ⟨r, hr⟩)
lemma blk_vox {k : ℕ} (b r : ℕ) (hb : b < k) (hr : r < M k) : (blk (vox b r hb hr)).val = b := by
  simp [blk, vox]
lemma rr_vox {k : ℕ} (b r : ℕ) (hb : b < k) (hr : r < M k) : (rr (vox b r hb hr)).val = r := by
  simp [rr, vox]

lemma u_lt_of_layer {k j : ℕ} (hk : 1 ≤ k) (hj : j + 1 ≤ k - 1) : u k (j + 1) < u k j := by
  have h := u_diff hk hj
  have hp := u_pos hk (show j ≤ k - 1 by omega)
  have : 0 < u k j - u k (j + 1) := by
    rcases Nat.eq_zero_or_pos (u k j - u k (j + 1)) with h0 | h0
    · rw [h0] at h; omega
    · exact h0
  omega

noncomputable def I0 {k : ℕ} (hk : 1 ≤ k) : Instance (k * M k) (Fin (k + k)) where
  budget := k
  approvals := appr
  cost := fun _ => 1
  n_pos := Nat.mul_pos (by omega) (M_pos hk)
  budget_pos := by exact_mod_cast hk
  cost_pos := fun _ => one_pos
  support_nonempty := fun p => by
    by_cases h1 : p.val < k
    · refine ⟨vox p.val 0 h1 (M_pos hk), ?_⟩
      rw [mem_filter, mem_appr, mem_block h1, blk_vox]; simp
    · by_cases h2 : p.val - k < k - 1
      · have hlt := u_lt_of_layer hk (j := p.val - k) (by omega)
        have hM := u_le_M hk (j := p.val - k) (by omega)
        refine ⟨vox 0 (u k (p.val - k + 1)) (by omega) (by omega), ?_⟩
        rw [mem_filter, mem_appr, mem_layer (by omega) h2, rr_vox]
        exact ⟨mem_univ _, le_rfl, hlt⟩
      · refine ⟨vox 0 0 (by omega) (M_pos hk), ?_⟩
        rw [mem_filter, mem_appr, mem_last (by omega) h2, rr_vox, blk_vox]
        exact ⟨mem_univ _, rfl, u_pos hk le_rfl⟩

/-! ### Greedy prefixes and representation. -/

def S (k j : ℕ) : Finset (Fin (k + k)) := univ.filter fun p => k ≤ p.val ∧ p.val < k + j

lemma find_layer {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (hr : r < M k) :
    ∀ j, j ≤ k - 1 → u k j ≤ r → ∃ i < j, u k (i + 1) ≤ r ∧ r < u k i := by
  intro j
  induction j with
  | zero => intro _ h; rw [u_zero] at h; omega
  | succ j ih =>
    intro hj h
    by_cases hr' : r < u k j
    · exact ⟨j, by omega, h, hr'⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) (by omega)
      exact ⟨i, by omega, h1, h2⟩

lemma inter_empty_iff {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k - 1) (v : Fin (k * M k)) :
    appr v ∩ S k j = ∅ ↔ (rr v).val < u k j := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    obtain ⟨i, hi, h1, h2⟩ := find_layer hk (rr v).val (rr v).isLt j hj hge
    have hp : (⟨k + i, by omega⟩ : Fin (k + k)) ∈ appr v ∩ S k j := by
      rw [mem_inter, mem_appr, mem_layer (by simp) (by simp; omega)]
      simp only [S, mem_filter, mem_univ, true_and]
      simp only [Nat.add_sub_cancel_left]
      exact ⟨⟨h1, h2⟩, by omega, by omega⟩
    rw [h] at hp; simp at hp
  · intro hr
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_inter, mem_appr] at hp
    obtain ⟨hm, hS⟩ := hp
    simp only [S, mem_filter, mem_univ, true_and] at hS
    rw [mem_layer hS.1 (by omega)] at hm
    have := u_anti hk (i := p.val - k + 1) (j := j) (by omega) hj
    omega

lemma score_eq {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k - 1) (q : Fin (k + k)) :
    greedyCCScore (I0 hk) (S k j) q =
      (#(univ.filter fun v : Fin (k * M k) => mem q v = true ∧ (rr v).val < u k j) : ℝ) := by
  unfold greedyCCScore supporters
  have hc : (I0 hk).cost q = 1 := rfl
  rw [hc, div_one, filter_filter]
  congr 2
  ext v
  simp only [mem_filter, mem_univ, true_and]
  have ha : (I0 hk).approvals v = appr v := rfl
  rw [ha, mem_appr, inter_empty_iff hk hj]

lemma cnt_le {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k - 1) (q : Fin (k + k)) (hq : q ∉ S k j) :
    #(univ.filter fun v : Fin (k * M k) => mem q v = true ∧ (rr v).val < u k j) ≤ u k j := by
  by_cases h1 : q.val < k
  · rw [cnt_prod _ (fun b : Fin k => b.val = q.val) (fun r : Fin (M k) => r.val < u k j)
      (fun v => by rw [mem_block h1])]
    rw [cntB h1, cntR (u_le_M hk hj)]; omega
  · have hqj : k + j ≤ q.val := by
      simp only [S, mem_filter, mem_univ, true_and, not_and, not_lt] at hq; exact hq (by omega)
    by_cases h2 : q.val - k < k - 1
    · calc _ ≤ #(univ.filter fun v : Fin (k * M k) => mem q v = true) := by
            apply card_le_card; intro v; simp only [mem_filter, mem_univ, true_and]
            exact fun h => h.1
        _ = k * (u k (q.val - k) - u k (q.val - k + 1)) := by
            rw [cnt_prod _ (fun _ : Fin k => True)
              (fun r : Fin (M k) => u k (q.val - k + 1) ≤ r.val ∧ r.val < u k (q.val - k))
              (fun v => by rw [mem_layer (by omega) h2]; simp)]
            rw [cntT, cntI (u_succ_le hk (by omega)) (u_le_M hk (by omega))]
        _ = u k (q.val - k) := u_diff hk (by omega)
        _ ≤ u k j := u_anti hk (by omega) (by omega)
    · calc _ ≤ #(univ.filter fun v : Fin (k * M k) => mem q v = true) := by
            apply card_le_card; intro v; simp only [mem_filter, mem_univ, true_and]
            exact fun h => h.1
        _ = 1 * u k (k - 1) := by
            rw [cnt_prod _ (fun b : Fin k => b.val = 0)
              (fun r : Fin (M k) => r.val < u k (k - 1))
              (fun v => by rw [mem_last (by omega) h2])]
            rw [cntB (by omega), cntR (u_le_M hk le_rfl)]
        _ ≤ u k j := by rw [one_mul]; exact u_anti hk hj le_rfl

def G {k : ℕ} (j : ℕ) (hj : j < k) : Fin (k + k) := ⟨k + j, by omega⟩

lemma cnt_G {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j < k) :
    #(univ.filter fun v : Fin (k * M k) => mem (G j hj) v = true ∧ (rr v).val < u k j) = u k j := by
  have hG : (G j hj).val = k + j := rfl
  by_cases h2 : j < k - 1
  · have h2' : (G j hj).val - k < k - 1 := by rw [hG]; omega
    rw [cnt_prod _ (fun _ : Fin k => True)
      (fun r : Fin (M k) => u k (j + 1) ≤ r.val ∧ r.val < u k j)
      (fun v => by
        rw [mem_layer (by rw [hG]; omega) h2']
        simp only [hG, Nat.add_sub_cancel_left, true_and]
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, h.2⟩)]
    rw [cntT, cntI (u_succ_le hk (by omega)) (u_le_M hk (by omega))]
    exact u_diff hk (by omega)
  · have hj' : j = k - 1 := by omega
    have h2' : ¬ (G j hj).val - k < k - 1 := by rw [hG]; omega
    rw [cnt_prod _ (fun b : Fin k => b.val = 0)
      (fun r : Fin (M k) => r.val < u k (k - 1))
      (fun v => by
        rw [mem_last (by rw [hG]; omega) h2', hj']
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, h.2⟩)]
    rw [cntB (by omega), cntR (u_le_M hk le_rfl), one_mul, hj']


/-! ### The GreedyCC run. -/

lemma card_S {k j : ℕ} (hj : j ≤ k) : #(S k j) = j := by
  unfold S
  rw [cntI (by omega) (by omega)]; omega

lemma cost_S {k : ℕ} (hk : 1 ≤ k) (T : Finset (Fin (k + k))) : costSet (I0 hk) T = #T := by
  unfold costSet
  have : ∀ p, (I0 hk).cost p = 1 := fun _ => rfl
  simp [this]

lemma S_zero (k : ℕ) : S k 0 = ∅ := by
  ext p; simp only [S, mem_filter, mem_univ, true_and]; simp

lemma S_succ {k j : ℕ} (hj : j < k) : insert (G j hj) (S k j) = S k (j + 1) := by
  ext p
  simp only [S, mem_insert, mem_filter, mem_univ, true_and, G, Fin.ext_iff]
  omega

lemma G_notin {k j : ℕ} (hj : j < k) : G j hj ∉ S k j := by
  simp [S, G]

lemma run {k : ℕ} (hk : 1 ≤ k) :
    ∀ m, m ≤ k → GreedyCCRun (I0 hk) (I0 hk).budget (S k (k - m)) (S k k) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [Nat.sub_zero]
    refine GreedyCCRun.stop _ (Or.inl ?_)
    intro p _
    rw [cost_S, card_S le_rfl]
    have hB : (I0 hk).budget = k := rfl
    have hc : (I0 hk).cost p = 1 := rfl
    rw [hB, hc]; linarith
  | succ m ih =>
    intro hm
    set j := k - (m + 1) with hjdef
    have hj : j < k := by omega
    have hj1 : j ≤ k - 1 := by omega
    have hnext : S k (k - m) = insert (G j hj) (S k j) := by
      rw [S_succ hj]; congr 1; omega
    refine GreedyCCRun.step (S k j) (S k k) (G j hj) ?_ ⟨G_notin hj, ?_⟩ ?_ ?_
    · refine ⟨vox 0 0 (by omega) (M_pos hk), ?_⟩
      show appr _ ∩ S k j = ∅
      rw [inter_empty_iff hk hj1, rr_vox]; exact u_pos hk hj1
    · rw [cost_S, card_S hj.le]
      have hB : (I0 hk).budget = k := rfl
      have hc : (I0 hk).cost (G j hj) = 1 := rfl
      rw [hB, hc]
      have : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hj
      exact this
    · intro q hq
      rw [score_eq hk hj1, score_eq hk hj1, cnt_G hk hj]
      exact_mod_cast cnt_le hk hj1 q hq.1
    · rw [← hnext]; exact ih (by omega)

/-! ### Coverage counts. -/

lemma rep_Q {k : ℕ} (hk : 1 ≤ k) :
    #(representedVoters (I0 hk) (S k k)) = k ^ k - (k - 1) ^ k := by
  have hSk : S k k = insert (G (k - 1) (by omega)) (S k (k - 1)) := by
    rw [S_succ]; congr 1; omega
  have hGv : ∀ v : Fin (k * M k), G (k - 1) (by omega) ∈ appr v ↔
      (blk v).val = 0 ∧ (rr v).val < u k (k - 1) := by
    intro v
    rw [mem_appr, mem_last (by simp [G]) (by simp [G])]
  have hnot : ∀ v : Fin (k * M k), ¬ ((I0 hk).approvals v ∩ S k k).Nonempty ↔
      ¬ (blk v).val = 0 ∧ (rr v).val < u k (k - 1) := by
    intro v
    have ha : (I0 hk).approvals v = appr v := rfl
    have key : ∀ (A T : Finset (Fin (k + k))) (g : Fin (k + k)),
        A ∩ insert g T = ∅ ↔ g ∉ A ∧ A ∩ T = ∅ := by
      intro A T g
      simp only [eq_empty_iff_forall_notMem, mem_inter, mem_insert]
      constructor
      · intro h
        exact ⟨fun hg => h g ⟨hg, Or.inl rfl⟩, fun x hx => h x ⟨hx.1, Or.inr hx.2⟩⟩
      · rintro ⟨h1, h2⟩ x ⟨hx, rfl | hx2⟩
        · exact h1 hx
        · exact h2 x ⟨hx, hx2⟩
    rw [ha, not_nonempty_iff_eq_empty, hSk, key, inter_empty_iff hk le_rfl, hGv]
    tauto
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k * M k))))
    (fun v => ((I0 hk).approvals v ∩ S k k).Nonempty)
  rw [card_univ, Fintype.card_fin] at hsum
  have hkM := kM hk
  rw [cnt_prod _ (fun b : Fin k => ¬ b.val = 0) (fun r : Fin (M k) => r.val < u k (k - 1)) hnot,
    cntBne hk, cntR (u_le_M hk le_rfl), last_count hk] at hsum
  unfold representedVoters
  omega

lemma rep_O {k : ℕ} (hk : 1 ≤ k) :
    #(representedVoters (I0 hk) (univ.filter fun p : Fin (k + k) => p.val < k)) = k ^ k := by
  unfold representedVoters
  rw [filter_true_of_mem, card_univ, Fintype.card_fin, kM hk]
  intro v _
  refine ⟨⟨(blk v).val, by omega⟩, ?_⟩
  rw [mem_inter, mem_filter]
  refine ⟨?_, mem_univ _, by simp⟩
  show _ ∈ appr v
  rw [mem_appr, mem_block (by simp)]

lemma card_O (k : ℕ) : #(univ.filter fun p : Fin (k + k) => p.val < k) = k := by
  rw [cntR (by omega)]

end GCCTightK

open GCCTightK in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = k ∧
      ∃ Q O : Finset (Fin m), IsGreedyCCOutcome I I.budget ∅ Q ∧ O.card ≤ k ∧
        ((representedVoters I Q).card : ℝ) =
          (1 - (1 - 1 / (k : ℝ)) ^ k) * (representedVoters I O).card := by
  refine ⟨k * M k, k + k, I0 hk, fun _ => rfl, rfl, S k k,
    univ.filter fun p : Fin (k + k) => p.val < k, ?_, (card_O k).le, ?_⟩
  · have h := run hk k le_rfl
    rw [Nat.sub_self, S_zero] at h
    exact h
  · rw [rep_Q hk, rep_O hk]
    have hle : (k - 1) ^ k ≤ k ^ k := Nat.pow_le_pow_left (by omega) k
    rw [Nat.cast_sub hle]
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have e : (1 - 1 / (k : ℝ)) * k = k - 1 := by field_simp
    rw [Nat.cast_sub hk, Nat.cast_one, sub_mul, one_mul, ← mul_pow, e]
