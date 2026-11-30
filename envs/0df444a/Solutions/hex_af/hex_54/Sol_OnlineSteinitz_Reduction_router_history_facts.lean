-- Prove2me | solution 1 for OnlineSteinitz.Reduction.router_history_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:07.281891+00:00
-- url     : https://prove2.me/submissions/0a1d97bd-7cc7-491f-963c-cb163423b015

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators

namespace OnlineSteinitz.Reduction.RouterAux
open OnlineSteinitz.Reduction

theorem leftSize_add_rightSize (m : ℕ) : leftSize m + rightSize m = m := by
  unfold leftSize rightSize; omega

theorem rightSize_le_leftSize (m : ℕ) : rightSize m ≤ leftSize m := by
  unfold leftSize rightSize; omega

theorem leftSize_lt {m : ℕ} (h : 2 ≤ m) : leftSize m < m := by
  unfold leftSize; omega

theorem rightSize_pos {m : ℕ} (h : 2 ≤ m) : 1 ≤ rightSize m := by
  unfold rightSize; omega

theorem internalRaw_zero (a m : ℕ) : internalRaw 0 a m = ∅ := by
  simp [internalRaw]

theorem internalRaw_succ_le (f a m : ℕ) (h : m ≤ 1) : internalRaw (f + 1) a m = ∅ := by
  simp [internalRaw, h]

theorem internalRaw_succ (f a m : ℕ) (h : ¬ m ≤ 1) :
    internalRaw (f + 1) a m = {(a, m)} ∪ internalRaw f a (leftSize m) ∪
      internalRaw f (a + leftSize m) (rightSize m) := by
  simp [internalRaw, h]

theorem mem_internalRaw : ∀ (fuel a m : ℕ) (q : ℕ × ℕ), q ∈ internalRaw fuel a m →
    a ≤ q.1 ∧ q.1 + q.2 ≤ a + m ∧ 2 ≤ q.2
  | 0, a, m, q, hq => by simp [internalRaw] at hq
  | f + 1, a, m, q, hq => by
    by_cases h : m ≤ 1
    · rw [internalRaw_succ_le f a m h] at hq; simp at hq
    · rw [internalRaw_succ f a m h] at hq
      simp only [Finset.mem_union, Finset.mem_singleton] at hq
      have hs := leftSize_add_rightSize m
      rcases hq with (rfl | hq) | hq
      · simp; omega
      · have := mem_internalRaw f _ _ q hq; omega
      · have := mem_internalRaw f _ _ q hq; omega

theorem nodeKey_fst {T a m : ℕ} (ha : a ≤ T) : (nodeKey T a m).1.val = a := by
  simp [nodeKey, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha)]

theorem nodeKey_snd {T a m : ℕ} (hm : m ≤ T) : (nodeKey T a m).2.val = m := by
  simp [nodeKey, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm)]

theorem nodeKey_inj {T a m b k : ℕ} (ha : a ≤ T) (hm : m ≤ T) (hb : b ≤ T) (hk : k ≤ T)
    (h : nodeKey T a m = nodeKey T b k) : a = b ∧ m = k := by
  constructor
  · rw [← nodeKey_fst (m := m) ha, ← nodeKey_fst (T := T) (m := k) hb, h]
  · rw [← nodeKey_snd (a := a) hm, ← nodeKey_snd (T := T) (a := b) hk, h]

theorem execute_append_single {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (xs : List E) (x : E) :
    execute rules ω (xs ++ [x]) = place rules ω (execute rules ω xs) x := by
  simp [execute, List.foldl_append]

theorem descend_support {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω) (ω : Node T → Ω) :
    ∀ (fuel a m : ℕ) (H : Node T → List (Visit E)) (x : E) (w : Node T),
      (∀ q ∈ internalRaw fuel a m, w ≠ nodeKey T q.1 q.2) →
      (descend rules ω fuel a m H x).2 w = H w
  | 0, a, m, H, x, w, _ => by simp [descend]
  | f + 1, a, m, H, x, w, hw => by
    by_cases h : m ≤ 1
    · simp [descend, h]
    · rw [internalRaw_succ f a m h] at hw
      have hu : w ≠ nodeKey T a m := hw (a, m) (by simp)
      simp only [descend, h, if_false]
      split
      · rw [descend_support rules ω f a _ _ x w (fun q hq => hw q (by simp [hq]))]
        simp [Function.update_of_ne hu]
      · rw [descend_support rules ω f _ _ _ x w (fun q hq => hw q (by simp [hq]))]
        simp [Function.update_of_ne hu]


theorem not_mem_child {T f a m c cm : ℕ} (hT : a + m ≤ T) (hcm : cm < m) (hc : c + cm ≤ a + m) :
    ∀ q ∈ internalRaw f c cm, nodeKey T a m ≠ nodeKey T q.1 q.2 := by
  intro q hq heq
  have hq' := mem_internalRaw f c cm q hq
  have := (nodeKey_inj (by omega) (by omega) (by omega) (by omega) heq).2
  omega

theorem descend_shape {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω) (ω : Node T → Ω) :
    ∀ (fuel a m : ℕ) (H : Node T → List (Visit E)) (x : E), a + m ≤ T → ∀ w : Node T,
      (descend rules ω fuel a m H x).2 w = H w ∨
      (descend rules ω fuel a m H x).2 w = H w ++
        [⟨x, rules w (ω w) (proposedHistory (H w)) x,
          quotaSign w.2.val (H w) (rules w (ω w) (proposedHistory (H w)) x)⟩]
  | 0, a, m, H, x, _, w => by simp [descend]
  | f + 1, a, m, H, x, hT, w => by
    by_cases h : m ≤ 1
    · simp [descend, h]
    · have hs := leftSize_add_rightSize m
      have hl := leftSize_lt (m := m) (by omega)
      have hr := rightSize_le_leftSize m
      simp only [descend, h, if_false]
      by_cases hwu : w = nodeKey T a m
      · subst hwu
        have hsnd : (nodeKey T a m).2.val = m := nodeKey_snd (by omega)
        right
        split
        · rw [descend_support rules ω f a _ _ x _ (not_mem_child hT hl (by omega))]
          simp [hsnd]
        · rw [descend_support rules ω f _ _ _ x _ (not_mem_child hT (by omega) (by omega))]
          simp [hsnd]
      · split
        · rcases descend_shape rules ω f a (leftSize m) _ x (by omega) w with h1 | h1 <;>
            rw [h1] <;> simp [Function.update_of_ne hwu]
        · rcases descend_shape rules ω f (a + leftSize m) (rightSize m) _ x (by omega) w with h1 | h1 <;>
            rw [h1] <;> simp [Function.update_of_ne hwu]

theorem repair_append {E : Type*} (m : ℕ) (props : List (E × Bool)) (e : E × Bool) :
    repair m (props ++ [e]) = repair m props ++ [⟨e.1, e.2, quotaSign m (repair m props) e.2⟩] := by
  simp [repair, List.foldl_append]

theorem signHistory_append {E Ω : Type*} (r : Signer E Ω) (t : Ω) (xs : List E) (x : E) :
    signHistory r t (xs ++ [x]) = signHistory r t xs ++ [(x, r t (signHistory r t xs) x)] := by
  simp [signHistory, List.foldl_append]

theorem history_inv {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω) (ω : Node T → Ω)
    (xs : List E) (u : Node T) :
    (execute rules ω xs).localHistory u =
        repair u.2.val (proposedHistory ((execute rules ω xs).localHistory u)) ∧
      proposedHistory ((execute rules ω xs).localHistory u) =
        signHistory (rules u) (ω u) (((execute rules ω xs).localHistory u).map Visit.vector) ∧
      (((execute rules ω xs).localHistory u).map Visit.vector).Sublist xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [execute, emptyRun, repair, signHistory, proposedHistory]
  | append_singleton xs x ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [execute_append_single]
    simp only [place]
    rcases descend_shape rules ω T 0 T (execute rules ω xs).localHistory x (by omega) u with hd | hd
    · rw [hd]
      exact ⟨h1, h2, h3.trans (List.sublist_append_left _ _)⟩
    · rw [hd]
      set h := (execute rules ω xs).localHistory u
      refine ⟨?_, ?_, ?_⟩
      · simp only [proposedHistory, List.map_append, List.map_cons, List.map_nil]
        rw [repair_append]
        simp only [proposedHistory] at h1
        rw [← h1]
      · simp only [proposedHistory, List.map_append, List.map_cons, List.map_nil]
        rw [signHistory_append]
        simp only [proposedHistory] at h2
        rw [← h2]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        exact h3.append (List.Sublist.refl _)

end OnlineSteinitz.Reduction.RouterAux

open OnlineSteinitz.Reduction

theorem solution {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (xs : List E) (u : Node T) (hu : u ∈ internalNodes T) :
    proposedHistory ((execute rules ω xs).localHistory u) =
        signHistory (rules u) (ω u) (((execute rules ω xs).localHistory u).map Visit.vector) ∧
      (execute rules ω xs).localHistory u =
        repair u.2.val (proposedHistory ((execute rules ω xs).localHistory u)) ∧
      (((execute rules ω xs).localHistory u).map Visit.vector).Sublist xs := by
  obtain ⟨h1, h2, h3⟩ := OnlineSteinitz.Reduction.RouterAux.history_inv rules ω xs u
  exact ⟨h2, h1, h3⟩
