-- Prove2me | solution 1 for MixedPB.equal_split_greedy_ejr1_factor_upper_bound_two_minus_sqrt2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:36:51.435928+00:00
-- url     : https://prove2.me/submissions/3bc28ada-23f2-4857-b554-64cf8e88db77

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace E1R

/-! Voters `Fin (a + 2m)`: `J = [0,a)`, outsiders `O = [a,a+m)`, members `M = [a+m,a+2m)`.
Projects `Fin (a + 4)`: `0 = F` (cost `e`, approved by `J ∪ O`), `1 = E` (cost `u`, approved
by `M`), `2, 3` (cost `u`, approved by `J ∪ M`), `4 + j = q_j` (cost `λ`, approved by `j ∈ J`).
Here `g = a + m`, `u = θ g / 2`, `λ = (g - u)/(g - 1)`, `e = u - λ`; every endowment is `1`. -/

structure Par where
  a : ℕ
  m : ℕ
  θ : ℝ
  ha : 1 ≤ a
  hm : 2 ≤ m
  ham : a ≤ m
  h1 : (m : ℝ) < θ * (a + m)
  h2 : 2 * (a : ℝ) < θ * (2 * a + m - 1)
  h3 : θ ≤ 1

variable (X : Par)

def NV : ℕ := X.a + 2 * X.m
def NP : ℕ := X.a + 4

def gR : ℝ := (X.a : ℝ) + X.m
def uv : ℝ := X.θ * gR X / 2
def lv : ℝ := (gR X - uv X) / (gR X - 1)
def ev : ℝ := uv X - lv X

theorem a_pos : (1 : ℝ) ≤ X.a := by exact_mod_cast X.ha
theorem m_two : (2 : ℝ) ≤ X.m := by exact_mod_cast X.hm
theorem am : (X.a : ℝ) ≤ X.m := by exact_mod_cast X.ham
theorem g_gt : 1 < gR X := by have := a_pos X; have := m_two X; unfold gR; linarith
theorem g_pos : 0 < gR X := by have := g_gt X; linarith

theorem θ_pos : 0 < X.θ := by
  by_contra h
  push Not at h
  have h1 := X.h1
  have : X.θ * ((X.a : ℝ) + X.m) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  have := m_two X
  linarith

theorem two_u : 2 * uv X = X.θ * gR X := by unfold uv; ring

theorem m_lt_2u : (X.m : ℝ) < 2 * uv X := by rw [two_u]; unfold gR; exact X.h1

theorem u_gt_one : 1 < uv X := by have := m_lt_2u X; have := m_two X; linarith

theorem u_le_m : uv X ≤ X.m := by
  have hθ := X.h3
  have hg := g_pos X
  have : X.θ * gR X ≤ gR X := by nlinarith
  have := am X
  have := two_u X
  unfold gR at *; linarith

theorem u_lt_g : uv X < gR X := by
  have := u_le_m X; have := a_pos X; unfold gR; linarith

theorem lv_pos : 0 < lv X := by
  have := u_lt_g X; have := g_gt X
  unfold lv; apply div_pos <;> linarith

theorem lv_mul : lv X * (gR X - 1) = gR X - uv X := by
  have h : gR X - 1 ≠ 0 := by have := g_gt X; linarith
  unfold lv; rw [div_mul_cancel₀ _ h]

theorem alv_lt : (X.a : ℝ) * lv X < uv X := by
  have hg := g_gt X
  have h2 := X.h2
  have key : (X.a : ℝ) * lv X * (gR X - 1) < uv X * (gR X - 1) := by
    rw [mul_assoc, lv_mul]
    have : uv X * (gR X - 1) - X.a * (gR X - uv X) =
        gR X / 2 * (X.θ * (2 * X.a + X.m - 1) - 2 * X.a) := by
      unfold uv gR; ring
    have hpos : 0 < gR X / 2 * (X.θ * (2 * X.a + X.m - 1) - 2 * X.a) := by
      have := g_pos X
      apply mul_pos (by linarith); linarith
    linarith
  exact lt_of_mul_lt_mul_right key (by linarith)

theorem lv_lt_u : lv X < uv X := by
  have := alv_lt X; have := lv_pos X; have := a_pos X
  nlinarith

theorem ev_pos : 0 < ev X := by have := lv_lt_u X; unfold ev; linarith

theorem ev_lt_g : ev X < gR X := by
  have := lv_pos X; have := u_lt_g X; unfold ev; linarith

theorem piJ : ev X / gR X + lv X = 1 := by
  have hg := g_pos X
  have hm := lv_mul X
  rw [div_add' _ _ _ hg.ne', div_eq_one_iff_eq hg.ne']
  unfold ev; linarith

theorem one_sub_pos : 0 < 1 - ev X / gR X := by
  rw [sub_pos, div_lt_one (g_pos X)]; exact ev_lt_g X

/-! ### The instance. -/

def appr (i : Fin (NV X)) : Finset (Fin (NP X)) :=
  Finset.univ.filter fun p =>
    (i.val < X.a ∧ (p.val = 0 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = i.val + 4)) ∨
      (X.a ≤ i.val ∧ i.val < X.a + X.m ∧ p.val = 0) ∨
      (X.a + X.m ≤ i.val ∧ 1 ≤ p.val ∧ p.val ≤ 3)

def cst (p : Fin (NP X)) : ℝ :=
  if p.val = 0 then ev X else if p.val ≤ 3 then uv X else lv X

def BG : ℝ := ev X + X.a * lv X

def bud : ℝ := BG X + ((X.m : ℝ) * (1 - ev X / gR X) + X.m)

def I : Instance (NV X) (Fin (NP X)) where
  budget := bud X
  approvals := appr X
  cost := cst X
  n_pos := by have := X.ha; unfold NV; omega
  budget_pos := by
    have := ev_pos X; have := lv_pos X; have := one_sub_pos X; have := a_pos X
    unfold bud BG; positivity
  cost_pos := fun p => by
    have := ev_pos X; have := lv_pos X; have := u_gt_one X
    unfold cst; split_ifs <;> linarith
  support_nonempty := fun p => by
    have := X.ha; have := X.hm; have hp := p.isLt
    unfold NP at hp
    by_cases h1 : p.val = 1
    · exact ⟨⟨X.a + X.m, by unfold NV; omega⟩, by simp [appr]; omega⟩
    by_cases h4 : 4 ≤ p.val
    · exact ⟨⟨p.val - 4, by unfold NV; omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨0, by unfold NV; omega⟩, by simp [appr]; omega⟩

theorem mem_appr (i : Fin (NV X)) (p : Fin (NP X)) :
    p ∈ (I X).approvals i ↔
      ((i.val < X.a ∧ (p.val = 0 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = i.val + 4)) ∨
        (X.a ≤ i.val ∧ i.val < X.a + X.m ∧ p.val = 0) ∨
        (X.a + X.m ≤ i.val ∧ 1 ≤ p.val ∧ p.val ≤ 3)) := by
  simp [I, appr]

theorem mem_supp (p : Fin (NP X)) (i : Fin (NV X)) :
    i ∈ supporters (I X) p ↔
      ((i.val < X.a ∧ (p.val = 0 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = i.val + 4)) ∨
        (X.a ≤ i.val ∧ i.val < X.a + X.m ∧ p.val = 0) ∨
        (X.a + X.m ≤ i.val ∧ 1 ≤ p.val ∧ p.val ≤ 3)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr X i p

def pF : Fin (NP X) := ⟨0, by unfold NP; omega⟩
def pE : Fin (NP X) := ⟨1, by unfold NP; omega⟩
def px : Fin (NP X) := ⟨2, by unfold NP; omega⟩
def py : Fin (NP X) := ⟨3, by unfold NP; omega⟩
def pq (j : ℕ) (hj : j < X.a) : Fin (NP X) := ⟨j + 4, by unfold NP; omega⟩

def Jset : Finset (Fin (NV X)) := Finset.univ.filter fun i => i.val < X.a
def Mset : Finset (Fin (NV X)) := Finset.univ.filter fun i => X.a + X.m ≤ i.val
def Gset : Finset (Fin (NV X)) := Finset.univ.filter fun i => i.val < X.a + X.m
def Hset : Finset (Fin (NV X)) := Finset.univ.filter fun i => i.val < X.a ∨ X.a + X.m ≤ i.val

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

theorem card_filter_ge (N a : ℕ) :
    (Finset.univ.filter (fun j : Fin N => a ≤ j.val)).card = N - a := by
  have : (Finset.univ.filter (fun j : Fin N => a ≤ j.val)).map Fin.valEmbedding =
      Finset.Ico a N := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨b, h1, rfl⟩; exact ⟨h1, b.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

theorem card_J : (Jset X).card = X.a := card_filter_lt _ _ (by unfold NV; omega)
theorem card_M : (Mset X).card = X.m := by
  rw [Mset, card_filter_ge]; unfold NV; omega
theorem card_G : (Gset X).card = X.a + X.m := card_filter_lt _ _ (by unfold NV; omega)

theorem H_eq : Hset X = Jset X ∪ Mset X := by
  ext i; simp only [Hset, Jset, Mset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
theorem JM_disj : Disjoint (Jset X) (Mset X) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [Jset, Mset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
theorem card_H : (Hset X).card = X.a + X.m := by
  rw [H_eq, Finset.card_union_of_disjoint (JM_disj X), card_J, card_M]

theorem supp_F : supporters (I X) (pF X) = Gset X := by
  ext i; rw [mem_supp]; simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and, pF, Fin.val_mk]
  simp only [true_or, and_true]; omega
theorem supp_E : supporters (I X) (pE X) = Mset X := by
  ext i; rw [mem_supp]; simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, pE]
  omega
theorem supp_xy (p : Fin (NP X)) (hp : 2 ≤ p.val ∧ p.val ≤ 3) : supporters (I X) p = Hset X := by
  ext i; rw [mem_supp]; simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_q (p : Fin (NP X)) (hp : 4 ≤ p.val) :
    supporters (I X) p = {⟨p.val - 4, by have := p.isLt; unfold NP at this; unfold NV; omega⟩} := by
  ext i; rw [mem_supp]; simp only [Finset.mem_singleton, Fin.ext_iff]
  have := p.isLt; unfold NP at this; omega
theorem card_supp_q (p : Fin (NP X)) (hp : 4 ≤ p.val) : (supporters (I X) p).card = 1 := by
  rw [supp_q X p hp, Finset.card_singleton]

theorem cases4 (p : Fin (NP X)) :
    p.val = 0 ∨ p.val = 1 ∨ (2 ≤ p.val ∧ p.val ≤ 3) ∨ 4 ≤ p.val := by omega

theorem card_supp_le (p : Fin (NP X)) : (supporters (I X) p).card ≤ X.a + X.m := by
  rcases cases4 X p with h | h | h | h
  · have : p = pF X := Fin.ext h
    rw [this, supp_F, card_G]
  · have : p = pE X := Fin.ext h
    rw [this, supp_E, card_M]; omega
  · rw [supp_xy X p h, card_H]
  · rw [card_supp_q X p h]; have := X.ha; omega

theorem cost_eq (p : Fin (NP X)) : (I X).cost p = cst X p := rfl
theorem cF : (I X).cost (pF X) = ev X := by simp [cost_eq, cst, pF]
theorem cost_mid (p : Fin (NP X)) (h1 : 1 ≤ p.val) (h3 : p.val ≤ 3) : (I X).cost p = uv X := by
  simp only [cost_eq, cst]; rw [if_neg (by omega), if_pos h3]
theorem cost_q (p : Fin (NP X)) (h : 4 ≤ p.val) : (I X).cost p = lv X := by
  simp only [cost_eq, cst]; rw [if_neg (by omega), if_neg (by omega)]
theorem cE : (I X).cost (pE X) = uv X := cost_mid X _ (by simp [pE]) (by simp [pE])

/-! ### Greedy. -/

def Q (k : ℕ) : Finset (Fin (NP X)) :=
  Finset.univ.filter fun p => p.val = 0 ∨ (4 ≤ p.val ∧ p.val < 4 + k)

def pre : Finset (Fin (NP X)) := Finset.univ.filter fun p => p.val = 0 ∨ 4 ≤ p.val

theorem Q_a : Q X X.a = pre X := by
  ext p; simp only [Q, pre, Finset.mem_filter, Finset.mem_univ, true_and]
  have := p.isLt; unfold NP at this; omega

theorem Q_zero : Q X 0 = {pF X} := by
  ext p; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff, pF]
  omega

theorem Q_succ (k : ℕ) (hk : k < X.a) : Q X (k + 1) = insert (pq X k hk) (Q X k) := by
  ext p; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff, pq]
  omega

theorem pq_notin (k : ℕ) (hk : k < X.a) : pq X k hk ∉ Q X k := by
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, pq]; omega

theorem costSet_Q (k : ℕ) (hk : k ≤ X.a) : costSet (I X) (Q X k) = ev X + k * lv X := by
  induction k with
  | zero => rw [Q_zero]; simp [costSet, cF]
  | succ k ih =>
    rw [Q_succ X k (by omega)]
    unfold costSet
    rw [Finset.sum_insert (pq_notin X k (by omega))]
    have := ih (by omega)
    unfold costSet at this
    rw [this, cost_q X (pq X k (by omega)) (by simp [pq])]
    push_cast; ring

theorem costSet_pre : costSet (I X) (pre X) = BG X := by
  rw [← Q_a, costSet_Q X _ le_rfl, BG]

theorem greedy_tail (d : ℕ) :
    ∀ k, k + d = X.a → GreedyRun (I X) (BG X) .standard (Q X k) (pre X) := by
  induction d with
  | zero =>
    intro k hk
    rw [show k = X.a by omega, Q_a]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    have := (I X).cost_pos p
    linarith
  | succ d ih =>
    intro k hk
    have hka : k < X.a := by omega
    have hc := costSet_Q X k hka.le
    have hl := lv_pos X
    refine GreedyRun.step_standard _ _ (pq X k hka) rfl
      ⟨⟨pq_notin X k hka, ?_⟩, fun q hq => ?_⟩ ?_
    · rw [hc, cost_q X (pq X k hka) (by simp [pq]), BG]
      have : (k : ℝ) + 1 ≤ X.a := by exact_mod_cast hka
      nlinarith
    · rw [card_supp_q X (pq X k hka) (by simp [pq])]
      obtain ⟨hq1, hq2⟩ := hq
      rw [hc, BG] at hq2
      have hcq : (I X).cost q < uv X := by
        have := alv_lt X
        have : (0 : ℝ) ≤ k * lv X := by positivity
        linarith
      rcases cases4 X q with h | h | h | h
      · exact absurd (by simp [Q]; omega) hq1
      · rw [cost_mid X q (by omega) (by omega)] at hcq; exact absurd hcq (lt_irrefl _)
      · rw [cost_mid X q (by omega) (by omega)] at hcq; exact absurd hcq (lt_irrefl _)
      · rw [card_supp_q X q h]
    · rw [← Q_succ X k hka]; exact ih (k + 1) (by omega)

theorem greedy : IsGreedyOutcome (I X) .standard (BG X) ∅ (pre X) := by
  have hl := lv_pos X
  have ha := a_pos X
  refine GreedyRun.step_standard _ _ (pF X) rfl
    ⟨⟨Finset.notMem_empty _, by simp only [costSet, Finset.sum_empty, cF, BG]; nlinarith⟩,
      fun q _ => by rw [supp_F, card_G]; exact card_supp_le X q⟩ ?_
  rw [show insert (pF X) (∅ : Finset (Fin (NP X))) = Q X 0 by rw [Q_zero]; simp]
  exact greedy_tail X X.a 0 (by omega)

/-! ### Equal-Split and rebalancing. -/

theorem sum_three (N a b : ℕ) (h1 : a ≤ b) (h2 : b ≤ N) (x y z : ℝ) :
    ∑ i : Fin N, (if i.val < a then x else if i.val < b then y else z) =
      (a : ℝ) * x + ((b : ℝ) - a) * y + ((N : ℝ) - b) * z := by
  have hf := Fin.sum_univ_eq_sum_range (fun j => if j < a then x else if j < b then y else z) N
  rw [hf, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ a by omega)
    (show a ≤ N by omega), ← Finset.sum_Ico_consecutive _ h1 h2]
  have e1 : ∑ j ∈ Finset.Ico 0 a, (if j < a then x else if j < b then y else z) =
      (a : ℝ) * x := by
    rw [Finset.sum_congr rfl (g := fun _ => x) (fun j hj => by
      rw [Finset.mem_Ico] at hj; rw [if_pos hj.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp
  have e2 : ∑ j ∈ Finset.Ico a b, (if j < a then x else if j < b then y else z) =
      ((b : ℝ) - a) * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun j hj => by
      rw [Finset.mem_Ico] at hj; rw [if_neg (by omega), if_pos hj.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1]
  have e3 : ∑ j ∈ Finset.Ico b N, (if j < a then x else if j < b then y else z) =
      ((N : ℝ) - b) * z := by
    rw [Finset.sum_congr rfl (g := fun _ => z) (fun j hj => by
      rw [Finset.mem_Ico] at hj; rw [if_neg (by omega), if_neg (by omega)])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h2]
  rw [e1, e2, e3]; ring

def πv (i : Fin (NV X)) : ℝ :=
  if i.val < X.a then 1 else if i.val < X.a + X.m then ev X / gR X else 0

theorem g_cast : (((X.a + X.m : ℕ)) : ℝ) = gR X := by unfold gR; push_cast; ring

theorem preJ (i : Fin (NV X)) (h1 : i.val < X.a) :
    pre X ∩ (I X).approvals i = {pF X, pq X i.val h1} := by
  ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pF, pq]
  rw [mem_appr]; omega

theorem es_val : equalSplitPayment (I X) (pre X) = πv X := by
  funext i
  unfold equalSplitPayment πv
  by_cases h1 : i.val < X.a
  · rw [preJ X i h1, if_pos h1, Finset.sum_pair (by simp [Fin.ext_iff, pF, pq]), supp_F, card_G,
      card_supp_q X (pq X i.val h1) (by simp [pq]), cF, cost_q X (pq X i.val h1) (by simp [pq]),
      g_cast]
    have := piJ X
    simp only [Nat.cast_one, div_one]
    exact this
  by_cases h2 : i.val < X.a + X.m
  · have : pre X ∩ (I X).approvals i = {pF X} := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, pF]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_pos h2, Finset.sum_singleton, supp_F, card_G, cF, g_cast]
  · have : pre X ∩ (I X).approvals i = ∅ := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_neg h2, Finset.sum_empty]

def bv (i : Fin (NV X)) : ℝ :=
  if i.val < X.a then 0 else if i.val < X.a + X.m then 1 - ev X / gR X else 1

def αA : ℝ := ((X.m : ℝ) * (1 - ev X / gR X) + X.m) / bud X
def αE : ℝ := 1 * (NV X : ℝ) / bud X

theorem NV_cast : ((NV X : ℕ) : ℝ) = (X.a : ℝ) + 2 * X.m := by unfold NV; push_cast; ring

theorem sum_bv : ∑ i, bv X i = (X.m : ℝ) * (1 - ev X / gR X) + X.m := by
  unfold bv
  rw [sum_three (NV X) X.a (X.a + X.m) (by omega) (by unfold NV; omega), NV_cast]
  push_cast; ring

theorem sum_πv : ∑ i, πv X i = BG X := by
  unfold πv
  rw [sum_three (NV X) X.a (X.a + X.m) (by omega) (by unfold NV; omega), NV_cast]
  have hg := g_pos X
  have hl : lv X = 1 - ev X / gR X := by have := piJ X; linarith
  unfold BG
  rw [hl]
  push_cast
  field_simp
  unfold gR
  ring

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

theorem endow (i : Fin (NV X)) : equalSplitPayment (I X) (pre X) i + bv X i = 1 := by
  rw [es_val]; unfold πv bv; split_ifs <;> ring

theorem profile :
    IsPreallocationProfile (I X) (pre X) (αA X) (equalSplitPayment (I X) (pre X)) (bv X) := by
  have h1 := one_sub_pos X
  have hb := (I X).budget_pos
  have hs := ev_pos X
  have hg := g_pos X
  refine ⟨by unfold αA; exact div_nonneg (by positivity) hb.le, ⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [es_val]; unfold πv; split_ifs <;> first | exact div_nonneg hs.le hg.le | norm_num
  · rw [es_val, sum_πv, costSet_pre]
  · apply rebalanced_of_const (I X) (αA X) 1
    · intro i; unfold bv; split_ifs <;> first | linarith | norm_num
    · rw [sum_bv, αA]; show _ = _ / bud X * bud X
      rw [div_mul_cancel₀ _ (show bud X ≠ 0 from hb.ne')]
    · exact endow X

theorem minshare :
    IsMinimumVoterBudgetShare (I X) (equalSplitPayment (I X) (pre X)) (bv X) (αE X) :=
  ⟨1, ⟨fun i => (endow X i).ge, ⟨⟨0, (I X).n_pos⟩, endow X _⟩⟩, rfl⟩

/-! ### MES. -/

theorem bv_M (i : Fin (NV X)) (hi : i ∈ Mset X) : bv X i = 1 := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_neg (by omega)]

def s0 : MESState (NV X) (Fin (NP X)) := ⟨pre X, bv X⟩

def fin : Finset (Fin (NP X)) := Finset.univ.filter fun p => p.val ≤ 1 ∨ 4 ≤ p.val

def r1 (i : Fin (NV X)) : ℝ :=
  if i.val < X.a then 0 else if i.val < X.a + X.m then 1 - ev X / gR X else 1 - uv X / X.m

def s1 : MESState (NV X) (Fin (NP X)) := ⟨fin X, r1 X⟩

theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset X, c = (X.m : ℝ) * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul]

theorem m_pos : (0 : ℝ) < X.m := by have := m_two X; linarith

theorem rhoE : 1 / (X.m : ℝ) * uv X = uv X / X.m := by ring

theorem u_div_le : uv X / X.m ≤ 1 := by
  rw [div_le_one (m_pos X)]; exact u_le_m X

theorem rate_E : MESRate (I X) (I X).cost (s0 X) (pE X) (1 / (X.m : ℝ)) := by
  have hm := m_pos X
  refine ⟨by positivity, ?_⟩
  rw [supp_E]
  simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => uv X / X.m) (fun i hi => by
    rw [bv_M X i hi, cE, rhoE, min_eq_right (u_div_le X)]), sum_M_const, cE]
  field_simp

theorem rate_E_ge (σ : ℝ) (h : MESRate (I X) (I X).cost (s0 X) (pE X) σ) :
    1 / (X.m : ℝ) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E] at hsum
  have hle : ∑ i ∈ Mset X, min ((s0 X).remaining i) (σ * (I X).cost (pE X)) ≤
      ∑ _i ∈ Mset X, σ * (I X).cost (pE X) := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, sum_M_const] at hle
  have hc := (I X).cost_pos (pE X)
  have hm := m_pos X
  rw [div_le_iff₀ hm]
  have : (I X).cost (pE X) * 1 ≤ (I X).cost (pE X) * (σ * X.m) := by nlinarith
  have := le_of_mul_le_mul_left this hc
  linarith

theorem rate_p_ge (p : Fin (NP X)) (hp : 2 ≤ p.val ∧ p.val ≤ 3) (σ : ℝ)
    (h : MESRate (I X) (I X).cost (s0 X) p σ) : 1 / (X.m : ℝ) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_xy X p hp, H_eq, Finset.sum_union (JM_disj X), cost_mid X p (by omega) hp.2] at hsum
  have h0 : ∑ i ∈ Jset X, min ((s0 X).remaining i) (σ * uv X) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [s0, bv, if_pos hi]
    exact min_le_left _ _
  have hle : ∑ i ∈ Mset X, min ((s0 X).remaining i) (σ * uv X) ≤ ∑ _i ∈ Mset X, σ * uv X :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  have hs : 0 < uv X := by have := u_gt_one X; linarith
  have hm := m_pos X
  rw [div_le_iff₀ hm]
  have : uv X * 1 ≤ uv X * (σ * X.m) := by nlinarith
  have := le_of_mul_le_mul_left this hs
  linarith

theorem funds_E : SupporterFunds (I X) (s0 X) (pE X) = X.m := by
  unfold SupporterFunds; rw [supp_E]; simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => bv_M X i hi), sum_M_const]
  ring

theorem pE_notin : pE X ∉ pre X := by simp [pre, pE]

theorem select1 : MESSelects (I X) (I X).cost (s0 X) (pE X) (1 / (X.m : ℝ)) := by
  refine ⟨⟨pE_notin X, by rw [funds_E, cE]; exact u_le_m X⟩,
    ⟨rate_E X, fun σ h => rate_E_ge X σ h⟩, fun q σ hq hσ => ?_⟩
  have hq1 := hq.1
  simp only [s0] at hq1
  rcases cases4 X q with h | h | h | h
  · exact absurd (by simp [pre]; omega) hq1
  · have : q = pE X := Fin.ext h
    subst this; exact rate_E_ge X σ hσ.1
  · exact rate_p_ge X q h σ hσ.1
  · exact absurd (by simp [pre]; omega) hq1

theorem ins_fin : insert (pE X) (pre X) = fin X := by
  ext p; simp only [pre, fin, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, pE]
  omega

theorem next1 : s1 X = mesNext (I X) (I X).cost (s0 X) (pE X) (1 / (X.m : ℝ)) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨(ins_fin X).symm, ?_⟩
  funext i
  rw [supp_E]
  by_cases hi : i ∈ Mset X
  · rw [if_pos hi, bv_M X i hi, cE, rhoE, min_eq_right (u_div_le X)]
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hi]
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    unfold r1 bv
    split_ifs <;> first | rfl | omega

theorem notin_fin (p : Fin (NP X)) (hp : p ∉ fin X) : 2 ≤ p.val ∧ p.val ≤ 3 := by
  simp only [fin, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega

theorem terminal : MESTerminal (I X) (s1 X) := by
  intro p hp
  have hp3 := notin_fin X p hp
  unfold SupporterFunds
  rw [supp_xy X p hp3, cost_mid X p (by omega) hp3.2, H_eq, Finset.sum_union (JM_disj X)]
  simp only [s1]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [r1, if_pos hi]),
    Finset.sum_congr rfl (g := fun _ => 1 - uv X / X.m) (fun i hi => by
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [r1]; rw [if_neg (by omega), if_neg (by omega)]), sum_M_const]
  have hm := m_pos X
  have := m_lt_2u X
  have : (X.m : ℝ) * (1 - uv X / X.m) = X.m - uv X := by field_simp
  linarith

theorem mes : IsCostMESOutcome (I X) (pre X) (bv X) (fin X) :=
  ⟨s1 X, MESRun.step (s0 X) (s1 X) (s1 X) (pE X) _ (select1 X) (next1 X) (MESRun.refl _),
    terminal X, rfl⟩

/-! ### The violation. -/

def Tset : Finset (Fin (NP X)) := {px X, py X}

theorem costT : costSet (I X) (Tset X) = 2 * uv X := by
  simp only [costSet, Tset]
  rw [Finset.sum_pair (by simp [Fin.ext_iff, px, py]), cost_mid X (px X) (by simp [px]) (by simp [px]),
    cost_mid X (py X) (by simp [py]) (by simp [py])]
  ring

theorem hT : Tset X ⊆ commonApproved (I X) (Hset X) := by
  intro p hp
  have hp3 : 2 ≤ p.val ∧ p.val ≤ 3 := by
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [px, py]
  rw [commonApproved, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [mem_appr]; omega

theorem sat_H (i : Fin (NV X)) (hi : i ∈ Hset X) : costSatisfaction (I X) i (fin X) ≤ uv X := by
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < X.a
  · have : fin X ∩ (I X).approvals i = {pF X, pq X i.val h1} := by
      ext p; simp only [Finset.mem_inter, fin, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pF, pq]
      rw [mem_appr]; omega
    rw [this, costSet, Finset.sum_pair (by simp [Fin.ext_iff, pF, pq]), cF,
      cost_q X _ (by simp [pq])]
    unfold ev; linarith
  · have : fin X ∩ (I X).approvals i = {pE X} := by
      ext p; simp only [Finset.mem_inter, fin, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, pE]
      rw [mem_appr]; omega
    rw [this, costSet, Finset.sum_singleton, cE]

theorem violation : ¬ EJR1 (I X) (αE X * X.θ) (fin X) := by
  intro h
  have hcoh : IsCohesive (I X) (αE X * X.θ) (Hset X) (Tset X) := by
    refine ⟨⟨⟨0, (I X).n_pos⟩, by simp [Hset]; have := X.ha; omega⟩, hT X, ?_⟩
    rw [costT, card_H]
    have hb := (I X).budget_pos
    have hN : (0 : ℝ) < (NV X : ℝ) := by exact_mod_cast (I X).n_pos
    have : αE X * X.θ * (((X.a + X.m : ℕ)) : ℝ) * (I X).budget / ((NV X : ℕ) : ℝ) =
        X.θ * gR X := by
      rw [g_cast]
      show 1 * (NV X : ℝ) / bud X * X.θ * gR X * bud X / (NV X : ℝ) = X.θ * gR X
      have : bud X ≠ 0 := hb.ne'
      field_simp
    rw [this, two_u]
  rcases h _ _ hcoh with h1 | ⟨i, hi, p, hp, hlt⟩
  · have : px X ∈ fin X := h1 (by simp [Tset])
    exact absurd this (by simp [fin, px])
  · rw [Finset.mem_sdiff] at hp
    have hp3 := notin_fin X p hp.2
    rw [costT, cost_mid X p (by omega) hp3.2] at hlt
    have := sat_H X i hi
    linarith

end E1R

end MixedPB

open MixedPB

theorem e1r_ejr1_antitone {n : ℕ} {P : Type} [Fintype P] [DecidableEq P] (I : Instance n P)
    (α α' : ℝ) (hα : α' ≤ α) (Pstar : Finset P) (h : EJR1 I α Pstar) : EJR1 I α' Pstar := by
  intro N' T hcoh
  apply h N' T
  refine ⟨hcoh.1, hcoh.2.1, le_trans hcoh.2.2 ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hb := I.budget_pos
  apply div_le_div_of_nonneg_right _ hn.le
  apply mul_le_mul_of_nonneg_right _ hb.le
  exact mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)

theorem solution (θ : ℝ) (hθ : 2 - Real.sqrt 2 < θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (αE * θ) Pstar := by
  intro hall
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2' : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set θ' := min θ (3 / 4) with hθ'
  have hθ'le : θ' ≤ 3 / 4 := min_le_right _ _
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  have hθ'gt : 2 - Real.sqrt 2 < θ' := lt_min hθ (by linarith)
  have hθ'pos : 0 < θ' := by linarith
  have h1θ : 0 < 1 - θ' := by linarith
  have hquad : θ' ^ 2 - 4 * θ' + 2 < 0 := by nlinarith
  have hint1 : 2 / θ' - 2 < θ' / (1 - θ') := by
    rw [div_sub' (by positivity), div_lt_div_iff₀ hθ'pos h1θ]
    nlinarith
  have hint2 : (1 : ℝ) < θ' / (1 - θ') := by
    rw [lt_div_iff₀ h1θ]; linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hint2 hint1)
  have hq1a : (1 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have hq1b : 2 / θ' - 2 < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by linarith : (0 : ℝ) < q)
  set a0 := q.den with ha0
  set m0 := q.num.natAbs with hm0
  have hnum : (0 : ℤ) < q.num := Rat.num_pos.mpr hqpos
  have hqam : (q : ℝ) = (m0 : ℝ) / a0 := by
    have : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    rw [this, hm0, ha0]
    congr 1
    have h' : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
    exact h'.symm
  have ha0R : (0 : ℝ) < a0 := by rw [ha0]; exact_mod_cast q.den_pos
  have ha0N : 1 ≤ a0 := by rw [ha0]; exact q.den_pos
  have hm0R : (a0 : ℝ) < m0 := by
    have := hq1a; rw [hqam, lt_div_iff₀ ha0R] at this; linarith
  -- (A) m0 < θ'(a0+m0)
  have hA : (m0 : ℝ) < θ' * (a0 + m0) := by
    have := hq2; rw [hqam, div_lt_div_iff₀ ha0R h1θ] at this; nlinarith
  -- (B) 2 a0 < θ'(2 a0 + m0)
  have hB : 2 * (a0 : ℝ) < θ' * (2 * a0 + m0) := by
    have := hq1b
    rw [hqam, div_sub' (by positivity), div_lt_div_iff₀ hθ'pos ha0R] at this
    nlinarith
  set δ := θ' * (2 * a0 + m0) - 2 * a0 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set N := ⌈θ' / δ⌉₊ + 2 with hN
  have hNR : θ' / δ + 1 < (N : ℝ) := by
    rw [hN]; push_cast
    have := Nat.le_ceil (θ' / δ)
    linarith
  have hNδ : θ' < N * δ := by
    have h' : θ' / δ < N := by linarith
    rwa [div_lt_iff₀ hδpos] at h'
  have hN2 : 2 ≤ N := by rw [hN]; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm0lt : a0 < m0 := by exact_mod_cast hm0R
  have hm0N : 1 ≤ m0 := by omega
  let X : E1R.Par :=
    { a := N * a0
      m := N * m0
      θ := θ'
      ha := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      hm := by nlinarith
      ham := Nat.mul_le_mul_left _ (by exact_mod_cast hm0R.le)
      h1 := by
        push_cast
        have := mul_lt_mul_of_pos_left hA hNpos
        nlinarith
      h2 := by
        push_cast
        nlinarith
      h3 := by linarith }
  have hv := E1R.violation X
  apply hv
  have hE := hall (E1R.I X) (E1R.BG X) (E1R.pre X) (E1R.fin X) (E1R.αA X) (E1R.αE X)
    (equalSplitPayment (E1R.I X) (E1R.pre X)) (E1R.bv X) (E1R.greedy X) rfl (E1R.profile X)
    (E1R.minshare X) (E1R.mes X)
  have hαE : 0 ≤ E1R.αE X := by
    unfold E1R.αE; have := (E1R.I X).budget_pos; positivity
  exact e1r_ejr1_antitone _ _ _ (mul_le_mul_of_nonneg_left hθ'θ hαE) _ hE
