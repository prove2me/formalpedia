-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.single_leader_path_vistas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:32:05.231375+00:00
-- url     : https://prove2.me/submissions/3ccbc781-c8c4-4803-a6bd-fcd5015bd47d

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace GluePaths
open scoped Classical
theorem sum_rep_eq {α : Type} (m k : ℕ) (f : Fin m → α) :
    ∑ z : Fin m, Multiset.replicate (if z.val = k then 1 else 0) (f z) =
      if h : k < m then {f ⟨k, h⟩} else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ k := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro z _
    have : z.val ≠ k := fun e => h (e ▸ z.isLt)
    simp [this]
theorem sum_ind_eq (m k : ℕ) :
    ∑ z : Fin m, (if z.val = k then 1 else 0 : ℕ) = if k < m then 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ k := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro z _
    have : z.val ≠ k := fun e => h (e ▸ z.isLt)
    simp [this]
def pathArcs (m : ℕ) (loop : Bool) (z y : Fin m) : ℕ :=
  (if z.val = y.val + 1 then 1 else 0) + (if y.val = z.val + 1 then 1 else 0) +
    (if loop = true ∧ z.val + 1 = m ∧ y.val + 1 = m then 1 else 0)
theorem incoming_path {α : Type} (m : ℕ) (loop : Bool) (y : Fin m) (f : Fin m → α) :
    ∑ z : Fin m, Multiset.replicate (pathArcs m loop z y) (f z) =
      (if h : y.val + 1 < m then {f ⟨y.val + 1, h⟩} else 0) +
      (if h : 1 ≤ y.val then {f ⟨y.val - 1, by omega⟩} else 0) +
      (if loop = true ∧ y.val + 1 = m then {f y} else 0) := by
  simp only [pathArcs, Multiset.replicate_add, Finset.sum_add_distrib]
  congr 1
  congr 1
  · exact sum_rep_eq m (y.val + 1) (fun z => f z)
  · have : ∀ z : Fin m, (if y.val = z.val + 1 then 1 else 0 : ℕ) =
        if 1 ≤ y.val then (if z.val = y.val - 1 then 1 else 0) else 0 := by
      intro z; split_ifs <;> omega
    simp_rw [this]
    by_cases h : 1 ≤ y.val
    · simp only [h, if_true]
      rw [sum_rep_eq m (y.val - 1) (fun z => f z), dif_pos (by omega), dif_pos trivial]
    · simp [h]
  · by_cases h : loop = true ∧ y.val + 1 = m
    · obtain ⟨hl, hy⟩ := h
      have : ∀ z : Fin m, (if loop = true ∧ z.val + 1 = m ∧ y.val + 1 = m then 1 else 0 : ℕ) =
          if z.val = y.val then 1 else 0 := by
        intro z; simp only [hl, true_and]; split_ifs <;> omega
      simp_rw [this]
      rw [sum_rep_eq m y.val (fun z => f z), dif_pos y.isLt, if_pos ⟨hl, hy⟩]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro z _
      have : ¬ (loop = true ∧ z.val + 1 = m ∧ y.val + 1 = m) := fun e => h ⟨e.1, e.2.2⟩
      simp [this]
theorem outdeg_path (m : ℕ) (loop : Bool) (z : Fin m) :
    ∑ y : Fin m, pathArcs m loop z y =
      (if 1 ≤ z.val then 1 else 0) + (if z.val + 1 < m then 1 else 0) +
      (if loop = true ∧ z.val + 1 = m then 1 else 0) := by
  simp only [pathArcs, Finset.sum_add_distrib]
  congr 1
  congr 1
  · have : ∀ y : Fin m, (if z.val = y.val + 1 then 1 else 0 : ℕ) =
        if 1 ≤ z.val then (if y.val = z.val - 1 then 1 else 0) else 0 := by
      intro y; split_ifs <;> omega
    simp_rw [this]
    by_cases h : 1 ≤ z.val
    · simp only [h, if_true]
      rw [sum_ind_eq m (z.val - 1), if_pos (by omega)]
    · simp [h]
  · rw [sum_ind_eq m (z.val + 1)]
  · by_cases h : loop = true ∧ z.val + 1 = m
    · obtain ⟨hl, hz⟩ := h
      have : ∀ y : Fin m, (if loop = true ∧ z.val + 1 = m ∧ y.val + 1 = m then 1 else 0 : ℕ) =
          if y.val = z.val then 1 else 0 := by
        intro y; simp only [hl, true_and]; split_ifs <;> omega
      simp_rw [this]
      rw [sum_ind_eq m z.val, if_pos z.isLt, if_pos ⟨hl, hz⟩]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro y _
      have : ¬ (loop = true ∧ z.val + 1 = m ∧ y.val + 1 = m) := fun e => h ⟨e.1, e.2.1⟩
      simp [this]
theorem path_stronglyConnected (m : ℕ) (loop : Bool) :
    StronglyConnected (pathArcs m loop) := by
  intro X hX hne
  by_contra hzero
  push Not at hzero
  have hsum : ∑ x ∈ X, ∑ y ∈ Finset.univ \ X, pathArcs m loop x y = 0 := by omega
  have closed : ∀ x ∈ X, ∀ y : Fin m, (y.val = x.val + 1 ∨ x.val = y.val + 1) → y ∈ X := by
    intro x hx y hy
    by_contra hyX
    have h1 := (Finset.sum_eq_zero_iff.mp hsum) x hx
    have h2 := (Finset.sum_eq_zero_iff.mp h1) y (by simp [hyX])
    simp only [pathArcs] at h2
    split_ifs at h2 <;> omega
  obtain ⟨i, hi⟩ := hX
  have up : ∀ d : ℕ, ∀ h : i.val + d < m, (⟨i.val + d, h⟩ : Fin m) ∈ X := by
    intro d
    induction d with
    | zero => intro h; simpa using hi
    | succ d ih =>
      intro h
      exact closed _ (ih (by omega)) _ (Or.inl (by simp; omega))
  have down : ∀ d : ℕ, ∀ h : d ≤ i.val, (⟨i.val - d, by omega⟩ : Fin m) ∈ X := by
    intro d
    induction d with
    | zero => intro h; simpa using hi
    | succ d ih =>
      intro h
      exact closed _ (ih (by omega)) _ (Or.inr (by simp; omega))
  apply hne
  apply Finset.eq_univ_of_forall
  intro k
  by_cases hk : i.val ≤ k.val
  · have := up (k.val - i.val) (by omega)
    convert this using 1
    ext; simp; omega
  · have := down (i.val - k.val) (by omega)
    convert this using 1
    ext; simp; omega
def allLeadersSmall (n : ℕ) : NetworkModel n where
  arcs := fun _ => pathArcs n false
  leaders := Finset.univ
def allLeadersLarge (n : ℕ) : NetworkModel (n + 1) where
  arcs := fun _ => pathArcs (n + 1) false
  leaders := Finset.univ.filter (fun i => i.val < n)
theorem history_succ_eq {m : ℕ} (G : NetworkModel m) (t : ℕ) (x : Fin m) :
    history G (t + 1) x = ((history G t x, outdegree G (t + 1) x,
      ∑ y : Fin m, Multiset.replicate (G.arcs (t + 1) y x) (history G t y)) :
        History t × ℕ × Multiset (History t)) := rfl
theorem history_succ_path {m : ℕ} (G : NetworkModel m) (loop : Bool) (t : ℕ)
    (hG : G.arcs (t + 1) = pathArcs m loop) (y : Fin m) :
    history G (t + 1) y = ((history G t y,
      (if 1 ≤ y.val then 1 else 0) + (if y.val + 1 < m then 1 else 0) +
        (if loop = true ∧ y.val + 1 = m then 1 else 0),
      (if h : y.val + 1 < m then {history G t ⟨y.val + 1, h⟩} else 0) +
      (if h : 1 ≤ y.val then {history G t ⟨y.val - 1, by omega⟩} else 0) +
      (if loop = true ∧ y.val + 1 = m then {history G t y} else 0)) :
        History t × ℕ × Multiset (History t)) := by
  rw [history_succ_eq]
  simp only [outdegree, hG]
  rw [outdeg_path, incoming_path]
theorem allLeaders_agree (n : ℕ) (t : ℕ) : ∀ (i : ℕ) (hi : i < n) (hi' : i < n + 1),
    i + t ≤ n - 1 →
      history (allLeadersSmall n) t ⟨i, hi⟩ = history (allLeadersLarge n) t ⟨i, hi'⟩ := by
  induction t with
  | zero =>
    intro i hi hi' _
    change (decide (_ ∈ (allLeadersSmall n).leaders) : Bool) =
      decide (_ ∈ (allLeadersLarge n).leaders)
    simp [allLeadersSmall, allLeadersLarge, hi]
  | succ t ih =>
    intro i hi hi' hb
    rw [history_succ_path (allLeadersSmall n) false t rfl,
      history_succ_path (allLeadersLarge n) false t rfl]
    simp only [Bool.false_eq_true, false_and, if_false, add_zero]
    have h1 : i + 1 < n := by omega
    simp only [dif_pos h1, dif_pos (show i + 1 < n + 1 by omega), if_pos h1,
      if_pos (show i + 1 < n + 1 by omega)]
    refine Prod.ext (ih i hi hi' (by omega)) (Prod.ext rfl ?_)
    simp only
    congr 1
    · rw [ih (i + 1) h1 (by omega) (by omega)]
    · by_cases h2 : 1 ≤ i
      · rw [dif_pos h2, dif_pos h2, ih (i - 1) (by omega) (by omega) (by omega)]
      · rw [dif_neg h2, dif_neg h2]
theorem allLeaders_paths (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : NetworkModel n) (G' : NetworkModel (n + 1)) (x : Fin n) (x' : Fin (n + 1)),
      Admissible G ∧ Admissible G' ∧ G.leaders.card = n ∧ G'.leaders.card = n ∧
      ∀ t : ℕ, t ≤ n - 1 → history G t x = history G' t x' := by
  refine ⟨allLeadersSmall n, allLeadersLarge n, ⟨0, by omega⟩, ⟨0, by omega⟩,
    ⟨by omega, ⟨⟨0, by omega⟩, by simp [allLeadersSmall]⟩,
      fun r _ => path_stronglyConnected n false⟩,
    ⟨by omega, ⟨⟨0, by omega⟩, by simp [allLeadersLarge]; omega⟩,
      fun r _ => path_stronglyConnected (n + 1) false⟩, ?_, ?_, ?_⟩
  · simp [allLeadersSmall]
  · simp only [allLeadersLarge]
    rw [Fin.card_filter_val_lt]
    omega
  · intro t ht
    exact allLeaders_agree n t 0 (by omega) (by omega) (by omega)
def oneLeaderPath (m : ℕ) : NetworkModel m where
  arcs := fun _ => pathArcs m true
  leaders := Finset.univ.filter (fun i => i.val = 0)
def farVista : (t : ℕ) → History t
  | 0 => (false : Bool)
  | t + 1 => ((farVista t, 2, {farVista t, farVista t}) : History t × ℕ × Multiset (History t))
theorem far_agree (m : ℕ) (t : ℕ) : ∀ (i : ℕ) (hi : i < m), t < i →
    history (oneLeaderPath m) t ⟨i, hi⟩ = farVista t := by
  induction t with
  | zero =>
    intro i hi hti
    change (decide (_ ∈ (oneLeaderPath m).leaders) : Bool) = false
    simp [oneLeaderPath]; omega
  | succ t ih =>
    intro i hi hti
    rw [history_succ_path (oneLeaderPath m) true t rfl]
    change _ = ((farVista t, 2, {farVista t, farVista t}) : History t × ℕ × Multiset (History t))
    refine Prod.ext (ih i hi (by omega)) (Prod.ext ?_ ?_)
    · simp only [true_and]
      split_ifs <;> omega
    · simp only [true_and]
      rw [dif_pos (show 1 ≤ i by omega), ih (i - 1) (by omega) (by omega)]
      by_cases h : i + 1 < m
      · rw [dif_pos h, ih (i + 1) h (by omega)]
        rw [if_neg (show ¬ (i + 1 = m) by omega)]
        simp [Multiset.insert_eq_cons]
      · rw [dif_neg h]
        rw [if_pos (show i + 1 = m by omega), ih i hi (by omega)]
        simp [Multiset.insert_eq_cons]
theorem oneLeader_agree (n : ℕ) (hn : 2 ≤ n) (t : ℕ) : ∀ (i : ℕ) (hi : i < n) (hi' : i < n + 1),
    i + t ≤ 2 * n - 2 →
      history (oneLeaderPath n) t ⟨i, hi⟩ = history (oneLeaderPath (n + 1)) t ⟨i, hi'⟩ := by
  induction t with
  | zero =>
    intro i hi hi' _
    change (decide (_ ∈ (oneLeaderPath n).leaders) : Bool) =
      decide (_ ∈ (oneLeaderPath (n + 1)).leaders)
    simp [oneLeaderPath]
  | succ t ih =>
    intro i hi hi' hb
    rw [history_succ_path (oneLeaderPath n) true t rfl,
      history_succ_path (oneLeaderPath (n + 1)) true t rfl]
    refine Prod.ext (ih i hi hi' (by omega)) (Prod.ext ?_ ?_)
    · simp only [true_and]
      split_ifs <;> omega
    · simp only [true_and]
      have hdown : (if h : 1 ≤ i then
            ({history (oneLeaderPath n) t ⟨i - 1, by omega⟩} : Multiset (History t)) else 0) =
          (if h : 1 ≤ i then
            ({history (oneLeaderPath (n + 1)) t ⟨i - 1, by omega⟩} : Multiset (History t)) else 0) := by
        by_cases h2 : 1 ≤ i
        · rw [dif_pos h2, dif_pos h2, ih (i - 1) (by omega) (by omega) (by omega)]
        · rw [dif_neg h2, dif_neg h2]
      by_cases h : i + 1 < n
      · rw [dif_pos h, dif_pos (show i + 1 < n + 1 by omega),
          ih (i + 1) h (by omega) (by omega), hdown]
        rw [if_neg (show ¬ (i + 1 = n) by omega),
          if_neg (show ¬ (i + 1 = n + 1) by omega)]
      · rw [dif_neg h, dif_pos (show i + 1 < n + 1 by omega), hdown]
        rw [if_pos (show (i + 1 = n) by omega),
          if_neg (show ¬ (i + 1 = n + 1) by omega)]
        rw [far_agree n t i hi (by omega), far_agree (n + 1) t (i + 1) (by omega) (by omega)]
        abel
theorem oneLeader_paths (n : ℕ) (hn : 2 ≤ n) :
    ∃ (G : NetworkModel n) (G' : NetworkModel (n + 1)) (x : Fin n) (x' : Fin (n + 1)),
      Admissible G ∧ Admissible G' ∧ G.leaders.card = 1 ∧ G'.leaders.card = 1 ∧
      ∀ t : ℕ, t ≤ 2 * n - 2 → history G t x = history G' t x' := by
  refine ⟨oneLeaderPath n, oneLeaderPath (n + 1), ⟨0, by omega⟩, ⟨0, by omega⟩,
    ⟨by omega, ⟨⟨0, by omega⟩, by simp [oneLeaderPath]⟩,
      fun r _ => path_stronglyConnected n true⟩,
    ⟨by omega, ⟨⟨0, by omega⟩, by simp [oneLeaderPath]⟩,
      fun r _ => path_stronglyConnected (n + 1) true⟩, ?_, ?_, ?_⟩
  · simp only [oneLeaderPath]
    rw [Finset.card_eq_one]
    refine ⟨⟨0, by omega⟩, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]
  · simp only [oneLeaderPath]
    rw [Finset.card_eq_one]
    refine ⟨⟨0, by omega⟩, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]
  · intro t ht
    exact oneLeader_agree n hn t 0 (by omega) (by omega) (by omega)
end GluePaths
end AnonymousDirectedCounting.Exact
open AnonymousDirectedCounting.Exact
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ (G : NetworkModel n) (G' : NetworkModel (n + 1)) (x : Fin n) (x' : Fin (n + 1)),
      Admissible G ∧ Admissible G' ∧ G.leaders.card = 1 ∧ G'.leaders.card = 1 ∧
      ∀ t : ℕ, t ≤ 2 * n - 2 → history G t x = history G' t x' :=
  GluePaths.oneLeader_paths n hn
