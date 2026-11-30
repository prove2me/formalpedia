-- Prove2me | solution 1 for OnlineSteinitz.Reduction.router_completion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:47:33.378891+00:00
-- url     : https://prove2.me/submissions/b81c46cd-c9db-48f2-bdec-620af3654087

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


/-- Invariant of a tree node `(b, k)`: its visit record lists, in placement order, the vectors
placed in `[b, b+k)` together with the flag "placed in the left child". -/
def NodeInv {E : Type*} (b k : ℕ) (h : List (Visit E)) (P : List (ℕ × E)) : Prop :=
  h.map (fun e => (e.vector, e.actual)) =
    (P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + k))).map
      (fun p => (p.2, decide (p.1 < b + leftSize k)))

theorem count_le_of_nodup {E : Type*} (P : List (ℕ × E)) (hnd : (P.map Prod.fst).Nodup)
    (b k : ℕ) : (P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + k))).length ≤ k := by
  set F := P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + k))
  have hF : (F.map Prod.fst).Nodup := hnd.sublist ((List.filter_sublist).map _)
  have hsub : (F.map Prod.fst).toFinset ⊆ Finset.Ico b (b + k) := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have := (List.mem_filter.1 hp).2
    simp only [decide_eq_true_eq] at this
    simp [Finset.mem_Ico]; omega
  calc F.length = (F.map Prod.fst).length := (List.length_map _).symm
    _ = (F.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hF).symm
    _ ≤ (Finset.Ico b (b + k)).card := Finset.card_le_card hsub
    _ = k := by simp

theorem count_split {E : Type*} (P : List (ℕ × E)) (a l r : ℕ) :
    (P.filter (fun p => decide (a ≤ p.1 ∧ p.1 < a + (l + r)))).length =
      (P.filter (fun p => decide (a ≤ p.1 ∧ p.1 < a + l))).length +
        (P.filter (fun p => decide (a + l ≤ p.1 ∧ p.1 < a + l + r))).length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.filter_cons]
    split_ifs <;> (try simp only [List.length_cons]) <;>
      (try simp only [decide_eq_true_eq] at *) <;> omega

theorem filter_lt_eq {E : Type*} (P : List (ℕ × E)) (a m l : ℕ) (hl : l ≤ m) :
    (P.filter (fun p => decide (a ≤ p.1 ∧ p.1 < a + m))).filter (fun p => decide (p.1 < a + l)) =
      P.filter (fun p => decide (a ≤ p.1 ∧ p.1 < a + l)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  by_cases h1 : a ≤ p.1 <;> by_cases h2 : p.1 < a + l <;> by_cases h3 : p.1 < a + m <;>
    simp [h1, h2, h3] <;> omega

theorem nodeInv_consequences {E : Type*} (b k : ℕ) (h : List (Visit E)) (P : List (ℕ × E))
    (hk : leftSize k ≤ k) (hinv : NodeInv b k h P) :
    h.map Visit.vector = (P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + k))).map Prod.snd ∧
    (h.filter (fun e => e.actual)).map Visit.vector =
      (P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + leftSize k))).map Prod.snd ∧
    h.length = (P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + k))).length ∧
    leftCount h = (P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + leftSize k))).length := by
  unfold NodeInv at hinv
  have e1 := congrArg (List.map Prod.fst) hinv
  have e2 := congrArg (fun l => (l.filter (fun q => q.2)).map Prod.fst) hinv
  simp only [List.map_map, List.filter_map] at e1 e2
  have e2' : (h.filter (fun e => e.actual)).map Visit.vector =
      (P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + leftSize k))).map Prod.snd := by
    rw [← filter_lt_eq P b k (leftSize k) hk]
    exact e2
  refine ⟨?_, e2', ?_, ?_⟩
  · exact e1
  · have := congrArg List.length hinv
    simpa using this
  · unfold leftCount
    have := congrArg List.length e2'
    simpa using this

theorem leaf_free {E : Type*} (P : List (ℕ × E)) (a : ℕ)
    (h : (P.filter (fun p => decide (a ≤ p.1 ∧ p.1 < a + 1))).length < 1) :
    a ∉ P.map Prod.fst := by
  intro hmem
  obtain ⟨p, hp, hpa⟩ := List.mem_map.1 hmem
  have : p ∈ P.filter (fun p => decide (a ≤ p.1 ∧ p.1 < a + 1)) :=
    List.mem_filter.2 ⟨hp, by simp [hpa]⟩
  have := List.length_pos_of_mem this
  omega

theorem disjoint_keys {T f c cm o om : ℕ} (hc : c + cm ≤ T) (ho : o + om ≤ T)
    (hdisj : c + cm ≤ o ∨ o + om ≤ c) (q q' : ℕ × ℕ) (hq : q ∈ internalRaw f o om)
    (hq' : q' ∈ internalRaw f c cm) : nodeKey T q.1 q.2 ≠ nodeKey T q'.1 q'.2 := by
  intro heq
  have h1 := mem_internalRaw f o om q hq
  have h2 := mem_internalRaw f c cm q' hq'
  have := nodeKey_inj (by omega) (by omega) (by omega) (by omega) heq
  omega

theorem nodeInv_append_out {E : Type*} (b k : ℕ) (h : List (Visit E)) (P : List (ℕ × E))
    (j : ℕ) (x : E) (hj : ¬ (b ≤ j ∧ j < b + k)) (hinv : NodeInv b k h P) :
    NodeInv b k h (P ++ [(j, x)]) := by
  unfold NodeInv at *
  simp [List.filter_append, hj, hinv]

theorem nodeInv_append_in {E : Type*} (b k : ℕ) (h : List (Visit E)) (P : List (ℕ × E))
    (j : ℕ) (x : E) (ε act : Bool) (hj1 : b ≤ j) (hj2 : j < b + k)
    (hact : act = decide (j < b + leftSize k)) (hinv : NodeInv b k h P) :
    NodeInv b k (h ++ [⟨x, ε, act⟩]) (P ++ [(j, x)]) := by
  unfold NodeInv at *
  simp [List.filter_append, hj1, hj2, hinv, hact]

theorem step_generic {T : ℕ} {E : Type*} (f a m c cm o om : ℕ)
    (H H' : Node T → List (Visit E)) (P : List (ℕ × E)) (x : E) (ε act : Bool) (j : ℕ)
    (hT : a + m ≤ T) (hcsub : a ≤ c ∧ c + cm ≤ a + m) (hosub : a ≤ o ∧ o + om ≤ a + m)
    (hdisj : c + cm ≤ o ∨ o + om ≤ c)
    (hmemsplit : ∀ q ∈ internalRaw (f + 1) a m,
      q = (a, m) ∨ q ∈ internalRaw f c cm ∨ q ∈ internalRaw f o om)
    (hj : c ≤ j ∧ j < c + cm) (hactj : act = decide (j < a + leftSize m))
    (hinv : ∀ q ∈ internalRaw (f + 1) a m, NodeInv q.1 q.2 (H (nodeKey T q.1 q.2)) P)
    (hmem : (a, m) ∈ internalRaw (f + 1) a m)
    (hH'u : H' (nodeKey T a m) = H (nodeKey T a m) ++ [⟨x, ε, act⟩])
    (hH'o : ∀ q ∈ internalRaw f o om, H' (nodeKey T q.1 q.2) = H (nodeKey T q.1 q.2))
    (hIH : ∀ q ∈ internalRaw f c cm, NodeInv q.1 q.2 (H' (nodeKey T q.1 q.2)) (P ++ [(j, x)])) :
    ∀ q ∈ internalRaw (f + 1) a m, NodeInv q.1 q.2 (H' (nodeKey T q.1 q.2)) (P ++ [(j, x)]) := by
  intro q hq
  rcases hmemsplit q hq with rfl | hq' | hq'
  · rw [hH'u]
    exact nodeInv_append_in _ _ _ _ _ _ _ _ (by omega) (by omega) hactj (hinv _ hmem)
  · exact hIH q hq'
  · rw [hH'o q hq']
    have hb := mem_internalRaw f o om q hq'
    exact nodeInv_append_out _ _ _ _ _ _ (by omega) (hinv q hq)


theorem descend_main {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω) (ω : Node T → Ω) :
    ∀ (fuel a m : ℕ) (H : Node T → List (Visit E)) (P : List (ℕ × E)) (x : E),
      a + m ≤ T → 1 ≤ m → m ≤ fuel + 1 → (P.map Prod.fst).Nodup →
      (∀ q ∈ internalRaw fuel a m, NodeInv q.1 q.2 (H (nodeKey T q.1 q.2)) P) →
      (P.filter (fun p => decide (a ≤ p.1 ∧ p.1 < a + m))).length < m →
      a ≤ (descend rules ω fuel a m H x).1 ∧ (descend rules ω fuel a m H x).1 < a + m ∧
      (descend rules ω fuel a m H x).1 ∉ P.map Prod.fst ∧
      ∀ q ∈ internalRaw fuel a m, NodeInv q.1 q.2
        ((descend rules ω fuel a m H x).2 (nodeKey T q.1 q.2))
        (P ++ [((descend rules ω fuel a m H x).1, x)])
  | 0, a, m, H, P, x, hT, hm1, hf, hnd, hinv, hcnt => by
    have : m = 1 := by omega
    subst this
    simp only [descend]
    refine ⟨le_refl _, by omega, leaf_free P a hcnt, ?_⟩
    intro q hq
    simp [internalRaw] at hq
  | f + 1, a, m, H, P, x, hT, hm1, hf, hnd, hinv, hcnt => by
    by_cases h : m ≤ 1
    · have : m = 1 := by omega
      subst this
      simp only [descend]
      rw [if_pos (le_refl 1)]
      refine ⟨le_refl _, by omega, leaf_free P a hcnt, ?_⟩
      intro q hq
      rw [internalRaw_succ_le f a 1 (le_refl _)] at hq
      simp at hq
    · have hs := leftSize_add_rightSize m
      have hl := leftSize_lt (m := m) (by omega)
      have hr := rightSize_le_leftSize m
      have hr1 := rightSize_pos (m := m) (by omega)
      have hmem : (a, m) ∈ internalRaw (f + 1) a m := by
        rw [internalRaw_succ f a m h]; simp
      have hmsplit : ∀ q ∈ internalRaw (f + 1) a m, q = (a, m) ∨
          q ∈ internalRaw f a (leftSize m) ∨ q ∈ internalRaw f (a + leftSize m) (rightSize m) := by
        intro q hq
        rw [internalRaw_succ f a m h] at hq
        simp only [Finset.mem_union, Finset.mem_singleton] at hq
        tauto
      have hmsplit' : ∀ q ∈ internalRaw (f + 1) a m, q = (a, m) ∨
          q ∈ internalRaw f (a + leftSize m) (rightSize m) ∨ q ∈ internalRaw f a (leftSize m) := by
        intro q hq
        rcases hmsplit q hq with h1 | h1 | h1 <;> tauto
      have hinvu : NodeInv a m (H (nodeKey T a m)) P := hinv (a, m) hmem
      obtain ⟨-, -, hlen, hlc⟩ := nodeInv_consequences a m _ P (by omega) hinvu
      have hsplit := count_split P a (leftSize m) (rightSize m)
      rw [hs] at hsplit
      have hL := count_le_of_nodup P hnd a (leftSize m)
      have hR := count_le_of_nodup P hnd (a + leftSize m) (rightSize m)
      have hsubL : ∀ q ∈ internalRaw f a (leftSize m), q ∈ internalRaw (f + 1) a m := by
        intro q hq; rw [internalRaw_succ f a m h]; simp [hq]
      have hsubR : ∀ q ∈ internalRaw f (a + leftSize m) (rightSize m),
          q ∈ internalRaw (f + 1) a m := by
        intro q hq; rw [internalRaw_succ f a m h]; simp [hq]
      simp only [descend, h, if_false]
      generalize hε : rules (nodeKey T a m) (ω (nodeKey T a m))
        (proposedHistory (H (nodeKey T a m))) x = ε
      generalize hact : quotaSign m (H (nodeKey T a m)) ε = act
      cases act with
      | true =>
        rw [if_pos rfl]
        set H1 := Function.update H (nodeKey T a m) (H (nodeKey T a m) ++ [⟨x, ε, true⟩]) with hH1
        have hne : leftCount (H (nodeKey T a m)) ≠ leftSize m := by
          intro he; simp [quotaSign, he] at hact
        have hinvc : ∀ q ∈ internalRaw f a (leftSize m),
            NodeInv q.1 q.2 (H1 (nodeKey T q.1 q.2)) P := by
          intro q hq
          have hne' := not_mem_child (f := f) hT hl (by omega) q hq
          rw [hH1, Function.update_of_ne (Ne.symm hne')]
          exact hinv q (hsubL q hq)
        obtain ⟨hj1, hj2, hjP, hIH⟩ := descend_main rules ω f a (leftSize m) H1 P x (by omega) (by omega)
          (by omega) hnd hinvc (by omega)
        refine ⟨hj1, by omega, hjP, ?_⟩
        refine step_generic f a m a (leftSize m) (a + leftSize m) (rightSize m) H _ P x ε true _ hT
          ⟨le_refl _, by omega⟩ ⟨by omega, by omega⟩ (Or.inl (le_refl _)) hmsplit ⟨hj1, hj2⟩
          (decide_eq_true hj2).symm hinv hmem ?_ ?_ hIH
        · rw [descend_support rules ω f a (leftSize m) H1 x _ (not_mem_child hT hl (by omega))]
          simp [hH1]
        · intro q hq
          rw [descend_support rules ω f a (leftSize m) H1 x _
            (fun q' hq' => disjoint_keys (by omega) (by omega) (Or.inl (le_refl _)) q q' hq hq')]
          rw [hH1, Function.update_of_ne (Ne.symm (not_mem_child hT (by omega) (by omega) q hq))]
      | false =>
        rw [if_neg (by simp)]
        set H1 := Function.update H (nodeKey T a m) (H (nodeKey T a m) ++ [⟨x, ε, false⟩]) with hH1
        have hcR : (P.filter (fun p => decide (a + leftSize m ≤ p.1 ∧
            p.1 < a + leftSize m + rightSize m))).length < rightSize m := by
          by_cases he : leftCount (H (nodeKey T a m)) = leftSize m
          · omega
          · have he2 : (H (nodeKey T a m)).length - leftCount (H (nodeKey T a m)) ≠ rightSize m := by
              intro he2; simp [quotaSign, he, he2] at hact
            omega
        have hinvc : ∀ q ∈ internalRaw f (a + leftSize m) (rightSize m),
            NodeInv q.1 q.2 (H1 (nodeKey T q.1 q.2)) P := by
          intro q hq
          have hne' := not_mem_child (f := f) hT (by omega) (by omega) q hq
          rw [hH1, Function.update_of_ne (Ne.symm hne')]
          exact hinv q (hsubR q hq)
        obtain ⟨hj1, hj2, hjP, hIH⟩ := descend_main rules ω f (a + leftSize m) (rightSize m) H1 P x
          (by omega) (by omega) (by omega) hnd hinvc hcR
        refine ⟨by omega, by omega, hjP, ?_⟩
        refine step_generic f a m (a + leftSize m) (rightSize m) a (leftSize m) H _ P x ε false _ hT
          ⟨by omega, by omega⟩ ⟨le_refl _, by omega⟩ (Or.inr (le_refl _)) hmsplit' ⟨hj1, hj2⟩
          (decide_eq_false (by omega)).symm hinv hmem ?_ ?_ hIH
        · rw [descend_support rules ω f _ _ H1 x _ (not_mem_child hT (by omega) (by omega))]
          simp [hH1]
        · intro q hq
          rw [descend_support rules ω f _ _ H1 x _
            (fun q' hq' => disjoint_keys (by omega) (by omega) (Or.inr (le_refl _)) q q' hq hq')]
          rw [hH1, Function.update_of_ne (Ne.symm (not_mem_child hT hl (by omega) q hq))]


theorem exec_inv {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω) (ω : Node T → Ω)
    (xs : List E) (hxs : xs.length ≤ T) :
    (execute rules ω xs).placed.map Prod.snd = xs ∧
      ((execute rules ω xs).placed.map Prod.fst).Nodup ∧
      (∀ p ∈ (execute rules ω xs).placed, p.1 < T) ∧
      ∀ q ∈ internalRaw T 0 T, NodeInv q.1 q.2
        ((execute rules ω xs).localHistory (nodeKey T q.1 q.2)) (execute rules ω xs).placed := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [execute, emptyRun], by simp [execute, emptyRun],
      by simp [execute, emptyRun], ?_⟩
    intro q _
    simp [execute, emptyRun, NodeInv]
  | append_singleton xs x ih =>
    simp only [List.length_append, List.length_singleton] at hxs
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    rw [execute_append_single]
    simp only [place]
    set P := (execute rules ω xs).placed
    have hPlen : P.length = xs.length := by
      rw [← List.length_map (f := Prod.snd), h1]
    have hfilt : P.filter (fun p => decide (0 ≤ p.1 ∧ p.1 < 0 + T)) = P := by
      rw [List.filter_eq_self]
      intro p hp
      simpa using h3 p hp
    obtain ⟨-, hj2, hjP, hinv'⟩ := descend_main rules ω T 0 T (execute rules ω xs).localHistory P x
      (by omega) (by omega) (by omega) h2 h4 (by rw [hfilt]; omega)
    refine ⟨by simp [h1], ?_, ?_, hinv'⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨h2, by simp, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      intro hab; subst hab; exact hjP ha
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact h3 p hp
      · simp only [List.mem_singleton] at hp; subst hp; simpa using hj2


theorem filter_singleton {E : Type*} : ∀ (L : List (ℕ × E)), (L.map Prod.fst).Nodup →
    ∀ (i : ℕ) (hi : i < L.length) (j : ℕ), L[i].1 = j → L.filter (fun e => e.1 == j) = [L[i]]
  | [], _, i, hi, _, _ => by simp at hi
  | e :: L, hnd, i, hi, j, hij => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hij
      subst hij
      rw [List.filter_cons, if_pos (by simp)]
      simp only [List.getElem_cons_zero, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro a ha hae
      simp only [beq_iff_eq] at hae
      exact hnd.1 (List.mem_map.2 ⟨a, ha, hae⟩)
    | succ i =>
      simp only [List.getElem_cons_succ] at hij ⊢
      have hi' : i < L.length := by simpa using hi
      have hne : e.1 ≠ j := by
        intro h
        apply hnd.1
        rw [h, ← hij]
        exact List.mem_map.2 ⟨L[i], List.getElem_mem hi', rfl⟩
      rw [List.filter_cons, if_neg (by simpa using hne)]
      exact filter_singleton L hnd.2 i hi' j hij

theorem split_last {E : Type*} [AddCommGroup E] (P : List (ℕ × E)) (b l : ℕ) :
    ((P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + (l + 1)))).map Prod.snd).sum =
      ((P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + l))).map Prod.snd).sum +
        ((P.filter (fun e => e.1 == b + l)).map Prod.snd).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.filter_cons]
    split_ifs <;> simp only [List.map_cons, List.sum_cons, ih] <;>
      (try simp only [decide_eq_true_eq, beq_iff_eq] at *) <;> first | (exfalso; omega) | abel

theorem interval_output {T : ℕ} {E : Type*} [AddCommGroup E] (r : Run T E) (b : ℕ) :
    ∀ l : ℕ, intervalTotal (output r) b l =
      ((r.placed.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + l))).map Prod.snd).sum
  | 0 => by
    have : r.placed.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + 0)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p _; simp only [decide_eq_true_eq]; omega
    simp only [intervalTotal, Finset.range_zero, Finset.sum_empty]
    rw [this]
    simp
  | l + 1 => by
    rw [split_last, ← interval_output r b l]
    simp only [intervalTotal, Finset.sum_range_succ]
    rfl

theorem count_full {T : ℕ} {E : Type*} (P : List (ℕ × E)) (hnd : (P.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ P, p.1 < T) (hlen : P.length = T) (b k : ℕ) (hbk : b + k ≤ T) :
    (P.filter (fun p => decide (b ≤ p.1 ∧ p.1 < b + k))).length = k := by
  obtain ⟨r, hr⟩ : ∃ r, T = b + (k + r) := ⟨T - b - k, by omega⟩
  have e0 : (P.filter (fun p => decide (0 ≤ p.1 ∧ p.1 < 0 + (b + (k + r))))).length = T := by
    rw [List.filter_eq_self.2, hlen]
    intro p hp
    have := hlt p hp
    simp only [decide_eq_true_eq]; omega
  have s1 := count_split P 0 b (k + r)
  have s2 := count_split P b k r
  have c1 := count_le_of_nodup P hnd 0 b
  have c3 := count_le_of_nodup P hnd (b + k) r
  have c2 := count_le_of_nodup P hnd b k
  simp only [Nat.zero_add] at s1 e0 c1
  omega

theorem completion {T : ℕ} (hT : 0 < T) {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (rules : Node T → Signer E Ω) (ω : Node T → Ω) (v : Fin T → E) :
    (∃ π : Equiv.Perm (Fin T), ∀ j : Fin T,
        output (execute rules ω (List.ofFn v)) j.val = v (π j) ∧
        ((execute rules ω (List.ofFn v)).placed[(π j).val]?).map Prod.fst = some j.val) ∧
      (∀ u ∈ internalNodes T,
        ((execute rules ω (List.ofFn v)).localHistory u).length = u.2.val ∧
        leftCount ((execute rules ω (List.ofFn v)).localHistory u) = leftSize u.2.val ∧
        splitError (output (execute rules ω (List.ofFn v))) u =
          localError u.2.val ((execute rules ω (List.ofFn v)).localHistory u)) := by
  obtain ⟨h1, h2, h3, h4⟩ := exec_inv rules ω (List.ofFn v) (by simp)
  set r := execute rules ω (List.ofFn v) with hr
  have hlen : r.placed.length = T := by
    rw [← List.length_map (f := Prod.snd), h1]; simp
  have hsnd : ∀ (i : ℕ) (hi : i < r.placed.length), r.placed[i].2 = v ⟨i, by omega⟩ := by
    intro i hi
    have := congrArg (fun l => l[i]?) h1
    simp only [List.getElem?_map, List.getElem?_ofFn] at this
    rw [List.getElem?_eq_getElem hi] at this
    simp only [Option.map_some] at this
    rw [dif_pos (by omega)] at this
    simpa using this
  refine ⟨?_, ?_⟩
  · let f : Fin T → Fin T := fun i => ⟨(r.placed[i.val]'(by omega)).1,
      h3 _ (List.getElem_mem _)⟩
    have hinj : Function.Injective f := by
      intro i i' hii'
      have e : (r.placed[i.val]'(by omega)).1 = (r.placed[i'.val]'(by omega)).1 :=
        congrArg Fin.val hii'
      have e' : (r.placed.map Prod.fst)[i.val]'(by simp; omega) =
          (r.placed.map Prod.fst)[i'.val]'(by simp; omega) := by
        simpa using e
      exact Fin.ext ((List.Nodup.getElem_inj_iff h2).1 e')
    have hbij := Finite.injective_iff_bijective.1 hinj
    let σ := Equiv.ofBijective f hbij
    refine ⟨σ.symm, fun j => ?_⟩
    have hfj : f (σ.symm j) = j := σ.apply_symm_apply j
    have hfst : (r.placed[(σ.symm j).val]'(by omega)).1 = j.val := congrArg Fin.val hfj
    constructor
    · unfold output
      rw [filter_singleton r.placed h2 (σ.symm j).val (by omega) j.val hfst]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hsnd]
    · rw [List.getElem?_eq_getElem (by omega)]
      simp [hfst]
  · intro u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
    have hb := mem_internalRaw T 0 T q hq
    have hls : leftSize q.2 ≤ q.2 := by unfold leftSize; omega
    obtain ⟨c1, c2, c3, c4⟩ := nodeInv_consequences q.1 q.2 _ _ hls (h4 q hq)
    rw [nodeKey_snd (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · rw [c3]; exact count_full _ h2 h3 hlen _ _ (by omega)
    · rw [c4]; exact count_full _ h2 h3 hlen _ _ (by unfold leftSize at hls ⊢; omega)
    · unfold splitError localError
      rw [nodeKey_fst (by omega), nodeKey_snd (by omega), interval_output, interval_output]
      have c2' : ((r.localHistory (nodeKey T q.1 q.2)).filter Visit.actual).map Visit.vector =
          (r.placed.filter (fun p => decide (q.1 ≤ p.1 ∧ p.1 < q.1 + leftSize q.2))).map
            Prod.snd := c2
      rw [c2', c1]

end OnlineSteinitz.Reduction.RouterAux

open OnlineSteinitz.Reduction

theorem solution {T : ℕ} (hT : 0 < T) {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (rules : Node T → Signer E Ω) (ω : Node T → Ω) (v : Fin T → E) :
    (∃ π : Equiv.Perm (Fin T), ∀ j : Fin T,
        output (execute rules ω (List.ofFn v)) j.val = v (π j) ∧
        ((execute rules ω (List.ofFn v)).placed[(π j).val]?).map Prod.fst = some j.val) ∧
      (∀ u ∈ internalNodes T,
        ((execute rules ω (List.ofFn v)).localHistory u).length = u.2.val ∧
        leftCount ((execute rules ω (List.ofFn v)).localHistory u) = leftSize u.2.val ∧
        splitError (output (execute rules ω (List.ofFn v))) u =
          localError u.2.val ((execute rules ω (List.ofFn v)).localHistory u)) :=
  OnlineSteinitz.Reduction.RouterAux.completion hT rules ω v
