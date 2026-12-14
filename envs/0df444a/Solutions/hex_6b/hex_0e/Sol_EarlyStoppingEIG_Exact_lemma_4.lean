-- Prove2me | solution 1 for EarlyStoppingEIG.Exact.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:14:01.04905+00:00
-- url     : https://prove2.me/submissions/665328a5-a0b5-4fbc-9c3c-bc63780b0f59

import Definitions.hex_26.hex_8f.Def_EarlyStoppingEIG_Exact_StatementContext

open EarlyStoppingEIG.Exact

variable {P : Parameters} {b : Bool} {E : Execution P}

private theorem signed_slots (b : Bool) (j : Party P) (v : LocalView P)
    (r q : ℕ) (hr : 2 ≤ r) (k : Party P) :
    reported j r (honestSigned P b j v r q) k = some (v.receipt (r - 1) k) := by
  have h : r ≠ 1 := by omega
  have dec (a : Receipt P) : decodeReceipt (encodeReceipt a) = some a := by
    cases a <;> rfl
  simp [reported, reportList, honestSigned, honestPayload, h, k.isLt, dec]

private def ValidHistory (P : Parameters) (v : LocalView P) : Prop :=
  ∀ r j m, v.receipt r j = some m → WellFormed P r j m

private theorem signed_valid (b : Bool) (j : Party P) (v : LocalView P)
    (r q : ℕ) (hv : ValidHistory P v) (send : RequiredToSend P j v r) :
    WellFormed P r j (honestSigned P b j v r q) := by
  cases r with
  | zero =>
    rcases send.2 with h | h <;> omega
  | succ r =>
    cases r with
    | zero =>
      have hj : j = P.sender := by
        rcases send.2 with h | h
        · exact h.2
        · omega
      subst j
      exact ⟨rfl, b, q, by simp [honestSigned, honestPayload]⟩
    | succ r =>
      rw [WellFormed]
      constructor
      · simp [honestSigned, honestPayload, reportList]
      · intro k
        exact ⟨_, signed_slots b j v (r + 2) q (by omega) k, hv (r + 1) k⟩

-- At the end of round u, receipts are valid and later slots are empty.
private def Clean (P : Parameters) (u : ℕ) (v : LocalView P) : Prop :=
  ValidHistory P v ∧
    ∀ r, u < r → v.own r = none ∧ ∀ j, v.receipt r j = none

private theorem clean_sign {v : LocalView P} {r : ℕ} (hv : Clean P r v)
    (i : Party P) (m : Message P) (hm : WellFormed P r i m) :
    Clean P r (recordOwn P i r m v) := by
  constructor
  · intro u j x hx
    by_cases hu : u = r
    · subst u
      by_cases hj : j = i
      · subst j
        simp [recordOwn] at hx
        exact hx ▸ hm
      · exact hv.1 r j x (by simpa [recordOwn, hj] using hx)
    · exact hv.1 u j x (by simpa [recordOwn, hu] using hx)
  · intro u hu
    simpa [recordOwn, ne_of_gt hu] using hv.2 u hu

private theorem clean_receive {v : LocalView P} {r : ℕ} (hv : Clean P r v)
    (i : Party P) (m : Message P) : Clean P r (receive P i r m v) := by
  unfold receive
  split
  · next h =>
      exact ⟨(clean_sign hv i m h.2.2).1, fun u hu => by
        simpa [ne_of_gt hu] using hv.2 u hu⟩
  · exact hv

private theorem clean_actions {X Y : World P} {r : ℕ} {as : List (Action P)}
    (acts : RoundActions P b r X as Y) (hx : ∀ i, Clean P r (X.views i)) :
    ∀ i, Clean P r (Y.views i) := by
  induction acts with
  | nil => exact hx
  | cons act _ ih =>
    apply ih
    intro i
    cases act with
    | sign j q _ send _ =>
      by_cases h : i = j
      · subst i
        simp only [Function.update_self]
        exact clean_sign (hx j) j _ (signed_valid b j _ r q (hx j).1 send)
      · simpa [h] using hx i
    | deliver a _ _ _ =>
      by_cases h : i = a.recipient
      · subst i
        simp only [Function.update_self]
        exact clean_receive (hx a.recipient) a.sender a.body
      · simpa [h] using hx i
    | _ => exact hx i

private theorem close_slots (b : Bool) (r : ℕ) (X : World P) (i : Party P) :
    ((closeWorld P b r X).views i).receipt = (X.views i).receipt ∧
    ((closeWorld P b r X).views i).own = (X.views i).own := by
  simp only [closeWorld, closeLocal]
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem clean_state (run : IsExecution P b E) (u : ℕ) :
    ∀ i, Clean P u ((E.state u).views i) := by
  induction u with
  | zero =>
    rw [run.1]
    simp [Clean, ValidHistory, initialWorld, emptyView]
  | succ u ih =>
    obtain ⟨X, acts, _, close⟩ := run.2.2 u
    have hX := clean_actions acts (fun i => ⟨(ih i).1, fun r hr =>
      (ih i).2 r (by omega)⟩)
    intro i
    rw [close]
    unfold Clean ValidHistory
    rw [(close_slots b (u+1) X i).1, (close_slots b (u+1) X i).2]
    exact hX i

private theorem start_empty (run : IsExecution P b E) (u : ℕ) :
    (E.state u).pending = [] ∧ (E.state u).sentTo = ∅ := by
  cases u with
  | zero => rw [run.1]; exact ⟨rfl, rfl⟩
  | succ u =>
    obtain ⟨_, _, _, close⟩ := run.2.2 u
    rw [close]
    exact ⟨rfl, rfl⟩

private def FromSnapshot (b : Bool) (j : Party P) (r : ℕ)
    (v : LocalView P) (m : Message P) : Prop :=
  ∃ q, m = honestSigned P b j v r q

-- Track the channel j → i relative to the view v at the start of the round.
-- The last two clauses give progress for local recording and network delivery.
private structure Link (b : Bool) (i j : Party P) (r : ℕ)
    (v : LocalView P) (X : World P) : Prop where
  activeI : (X.views i).halt = none
  activeJ : (X.views j).halt = none
  prev : (X.views j).receipt (r - 1) = v.receipt (r - 1)
  own : ∀ m, (X.views j).own r = some m → FromSnapshot b j r v m
  pending : ∀ a ∈ X.pending, a.sender = j → FromSnapshot b j r v a.body
  stored : ∀ m, (X.views i).receipt r j = some m → FromSnapshot b j r v m
  self : i = j → (X.views i).receipt r j = none → (X.views j).own r = none
  sent : (j, i) ∈ X.sentTo → (X.views i).receipt r j = none →
    ∃ a ∈ X.pending, a.sender = j ∧ a.recipient = i

variable {i j : Party P} {r : ℕ} {v : LocalView P} {X Y : World P}

private theorem link_sign (h : Link b i j r v X) (hr : 2 ≤ r)
    (k : Party P) (m : Message P) (good : j = k → FromSnapshot b j r v m) :
    Link b i j r v { X with
      views := Function.update X.views k (recordOwn P k r m (X.views k)) } := by
  let V := Function.update X.views k (recordOwn P k r m (X.views k))
  have halt (p : Party P) : (V p).halt = (X.views p).halt := by
    by_cases e : p = k <;> simp [V, e, recordOwn]
  have recEq : (V i).receipt r j =
      if i = k ∧ j = k then some m else (X.views i).receipt r j := by
    by_cases ei : i = k <;> by_cases ej : j = k <;> simp [V, ei, ej, recordOwn]
  refine ⟨(halt i).trans h.activeI, (halt j).trans h.activeJ, ?_, ?_, h.pending,
    ?_, ?_, ?_⟩
  · have ne : r - 1 ≠ r := by omega
    refine Eq.trans ?_ h.prev
    by_cases e : j = k <;> simp [e, recordOwn, ne]
  · intro x hx
    by_cases e : j = k
    · have eq : m = x := by simpa [e, recordOwn] using hx
      exact eq ▸ good e
    · exact h.own x (by simpa [e] using hx)
  · intro x hx
    change (V i).receipt r j = some x at hx
    rw [recEq] at hx
    split at hx
    · next e => exact Option.some.inj hx ▸ good e.2
    · exact h.stored x hx
  · intro ij hrj
    change (V i).receipt r j = none at hrj
    by_cases e : j = k
    · rw [recEq, if_pos ⟨ij.trans e, e⟩] at hrj
      contradiction
    · have old : (X.views i).receipt r j = none := by simpa [recEq, e] using hrj
      simpa [e] using h.self ij old
  · intro hs hrj
    apply h.sent hs
    change (V i).receipt r j = none at hrj
    rw [recEq] at hrj
    split at hrj
    · contradiction
    · exact hrj

private theorem link_send (h : Link b i j r v X) (a : Packet P)
    (good : a.sender = j → FromSnapshot b j r v a.body) :
    Link b i j r v { X with
      exposed := insert a.body X.exposed
      pending := X.pending ++ [a]
      sentTo := insert (a.sender, a.recipient) X.sentTo } := by
  refine ⟨h.activeI, h.activeJ, h.prev, h.own, ?_, h.stored, h.self, ?_⟩
  · intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h.pending c hc
    · exact good
  · intro hs hn
    simp only [Finset.mem_insert, Prod.mk.injEq] at hs
    rcases hs with ⟨es, er⟩ | hs
    · exact ⟨a, by simp, es.symm, er.symm⟩
    · obtain ⟨c, hc, eqs, eqr⟩ := h.sent hs hn
      exact ⟨c, List.mem_append_left _ hc, eqs, eqr⟩

-- Removing a packet, either by delivery or by permitted deletion. In the
-- latter case its sender cannot be j, so the tested channel is unchanged.
private theorem link_remove (h : Link b i j r v X) (a : Packet P)
    (before after : List (Packet P)) (hq : X.pending = before ++ [a] ++ after)
    (V : Party P → LocalView P)
    (halt : ∀ p, (V p).halt = (X.views p).halt)
    (prev : (V j).receipt (r - 1) = (X.views j).receipt (r - 1))
    (own : (V j).own = (X.views j).own)
    (slot : (V i).receipt r j =
      if a.sender = j ∧ a.recipient = i ∧ (X.views i).receipt r j = none
      then some a.body else (X.views i).receipt r j) :
    Link b i j r v { X with views := V, pending := before ++ after } := by
  refine ⟨(halt i).trans h.activeI, (halt j).trans h.activeJ, prev.trans h.prev,
    fun m hm => h.own m (by simpa [own] using hm), ?_, ?_, ?_, ?_⟩
  · intro c hc
    apply h.pending c
    rw [hq]
    simp only [List.mem_append] at hc ⊢
    tauto
  · intro m hm
    change (V i).receipt r j = some m at hm
    rw [slot] at hm
    split at hm
    · next e =>
        exact Option.some.inj hm ▸ h.pending a (by simp [hq]) e.1
    · exact h.stored m hm
  · intro e hn
    change (V i).receipt r j = none at hn
    rw [slot] at hn
    split at hn
    · contradiction
    · exact congrFun own r |>.trans (h.self e hn)
  · intro hs hn
    change (V i).receipt r j = none at hn
    rw [slot] at hn
    split at hn
    · contradiction
    · next notdel =>
        obtain ⟨c, hc, cs, cr⟩ := h.sent hs hn
        refine ⟨c, ?_, cs, cr⟩
        rw [hq] at hc
        simp only [List.mem_append, List.mem_singleton] at hc ⊢
        rcases hc with (hc | rfl) | hc
        · exact Or.inl hc
        · exact (notdel ⟨cs, cr, hn⟩).elim
        · exact Or.inr hc

private theorem link_step {act : EarlyStoppingEIG.Exact.Action P}
    (step : ActionStep P b r X act Y) (hj : j ∉ X.corrupt)
    (hr : 2 ≤ r) (h : Link b i j r v X)
    (valid : ∀ m, FromSnapshot b j r v m → WellFormed P r j m) :
    Link b i j r v Y := by
  cases step with
  | corrupt =>
    exact ⟨h.activeI, h.activeJ, h.prev, h.own, h.pending, h.stored, h.self, h.sent⟩
  | sign k q =>
    apply link_sign h hr
    intro e
    subst k
    exact ⟨q, by simp only [honestSigned, honestPayload, h.prev]⟩
  | send a allowed =>
    apply link_send h
    intro hs
    rw [hs] at allowed
    rcases allowed with ⟨hbad, _⟩ | ⟨_, _, hm, _⟩
    · exact (hj hbad).elim
    · exact h.own a.body hm
  | delete a before after queued compromised =>
    have ne : a.sender ≠ j := fun e => hj (e ▸ compromised)
    exact link_remove h a before after queued X.views (fun _ => rfl) rfl rfl
      (by simp [ne])
  | deliver a before after queued =>
    refine link_remove h a before after queued
      (Function.update X.views a.recipient
        (receive P a.sender r a.body (X.views a.recipient))) ?_ ?_ ?_ ?_
    · intro p
      by_cases e : p = a.recipient
      · subst p
        rw [Function.update_self]
        unfold receive
        split <;> rfl
      · rw [Function.update_of_ne e]
    · have ne : r - 1 ≠ r := by omega
      by_cases e : j = a.recipient
      · subst j
        rw [Function.update_self]
        unfold receive
        split <;> simp [ne]
      · rw [Function.update_of_ne e]
    · by_cases e : j = a.recipient
      · subst j
        rw [Function.update_self]
        unfold receive
        split <;> rfl
      · rw [Function.update_of_ne e]
    · by_cases e : a.recipient = i
      · subst i
        rw [Function.update_self]
        by_cases es : a.sender = j
        · have wf := valid a.body (h.pending a (by simp [queued]) es)
          by_cases hn : (X.views a.recipient).receipt r j = none <;>
            simp [receive, es, h.activeI, hn, wf]
        · unfold receive
          split <;> simp [es, Ne.symm es]
      · simp [e, Ne.symm e]

private theorem corrupt_mono {as : List (Action P)} (acts : RoundActions P b r X as Y) :
    X.corrupt ⊆ Y.corrupt := by
  induction acts with
  | nil => exact Finset.Subset.refl _
  | cons step _ ih =>
    cases step with
    | corrupt => exact Finset.Subset.trans (Finset.subset_insert _ _) ih
    | _ => exact ih

private theorem link_actions {as : List (Action P)} (acts : RoundActions P b r X as Y)
    (hj : j ∉ Y.corrupt) (hr : 2 ≤ r) (h : Link b i j r v X)
    (valid : ∀ m, FromSnapshot b j r v m → WellFormed P r j m) :
    Link b i j r v Y := by
  induction acts with
  | nil => exact h
  | cons step rest ih =>
    have sub := corrupt_mono (RoundActions.cons step rest)
    exact ih hj (link_step step (fun e => hj (sub e)) hr h valid)

private theorem final_halt (run : IsExecution P b E) (hi : Honest P E i) :
    ((E.state (P.t + 1)).views i).halt ≠ none := by
  obtain ⟨X, _, _, close⟩ := run.2.2 P.t
  have hc := hi (P.t + 1)
  rw [close] at hc ⊢
  change i ∉ X.corrupt at hc
  have stop : (P.t + 1 = 1 ∧ P.t = 0) ∨
      (2 ≤ P.t + 1 ∧ P.t + 1 ≤ P.t + 1 ∧
        (P.t + 1 = P.t + 1 ∨ coverAccepts P i (X.views i) (P.t + 1))) := by
    by_cases h : P.t = 0
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, le_rfl, Or.inl rfl⟩
  simp only [closeWorld, if_neg hc, closeLocal, if_pos stop]
  split
  · next hs =>
      intro he
      simp [he] at hs
  · exact nofun

private theorem forwarded (run : IsExecution P b E) (u : ℕ)
    (hi : Honest P E i) (hj : Honest P E j)
    (ai : ((E.state u).views i).halt = none) (aj : ((E.state u).views j).halt = none)
    (lo : 2 ≤ u + 1) (up : u + 1 ≤ P.t + 1) :
    ∃ q, ((E.state (u + 1)).views i).receipt (u + 1) j =
      some (honestSigned P b j ((E.state u).views j) (u + 1) q) := by
  obtain ⟨X, acts, ready, close⟩ := run.2.2 u
  have ci := hi (u + 1)
  have cj := hj (u + 1)
  rw [close] at ci cj ⊢
  change i ∉ X.corrupt at ci
  change j ∉ X.corrupt at cj
  rw [(close_slots b (u + 1) X i).1]
  have clean := clean_state run u
  have ho := ((clean j).2 (u + 1) (by omega)).1
  have hs := ((clean i).2 (u + 1) (by omega)).2 j
  have start : Link b i j (u + 1) ((E.state u).views j) (E.state u) := by
    obtain ⟨hp, ht⟩ := start_empty run u
    exact ⟨ai, aj, rfl, by simp [ho], by simp [hp], by simp [hs],
      fun _ _ => ho, by simp [ht]⟩
  have link := link_actions acts cj lo start (by
    rintro m ⟨q, rfl⟩
    exact signed_valid b j _ _ q (clean j).1 ⟨aj, Or.inr ⟨lo, up⟩⟩)
  have finish := ready.1 j cj ⟨link.activeJ, Or.inr ⟨lo, up⟩⟩
  cases e : (X.views i).receipt (u + 1) j with
  | none =>
    exfalso
    by_cases eq : i = j
    · have present := finish.1
      simp [link.self eq e] at present
    · obtain ⟨a, ha, es, er⟩ := link.sent (finish.2 i eq) e
      exact ready.2 a ha (by rwa [es]) (by rwa [er]) (by rw [er]; exact link.activeI)
  | some m =>
    obtain ⟨q, hq⟩ := link.stored m e
    exact ⟨q, congrArg some hq⟩

-- Reading the parent from its last receipt also covers the singleton path.
private theorem parent_read (v : LocalView P) (w : List (Party P))
    (hd : w.head? = some P.sender) (k : Party P) (rest : List (Party P))
    (rev : w.reverse = k :: rest) :
    rawValue P v w = readPath P (k :: rest).dropLast (v.receipt w.length k) := by
  have len : w.length = rest.length + 1 := by simpa using congrArg List.length rev
  cases rest with
  | nil => simp [rawValue, rev, len, readPath]
  | cons l tail =>
    cases tail with
    | nil =>
      have eq := congrArg List.reverse rev
      rw [List.reverse_reverse] at eq
      rw [eq] at hd
      simp at hd
      subst l
      simp [rawValue, rev, len, readPath, List.headD]
    | cons m tail =>
      simp [rawValue, rev, len, readPath, List.headD]

theorem solution (P : Parameters) (input : Bool) (E : Execution P)
    (run : IsExecution P input E)
    (i j : Party P) (w : List (Party P))
    (hi : Honest P E i) (hj : Honest P E j) (path : IsPath P w) (outside : j ∉ w)
    (ai : Active P E i (w.length + 1)) (aj : Active P E j (w.length + 1)) :
    rawValue P ((E.state (w.length + 1)).views i) (w ++ [j]) =
      rawValue P ((E.state w.length).views j) w := by
  have ai' : ((E.state w.length).views i).halt = none := ai.2
  have aj' : ((E.state w.length).views j).halt = none := aj.2
  obtain ⟨hd, nd, hlen, bound⟩ := path
  have ne : w.length ≠ P.t + 1 := fun e => final_halt run hi (e ▸ ai')
  have child : IsPath P (w ++ [j]) := by
    refine ⟨by simp [List.head?_append, hd], ?_, by simp, ?_⟩
    · refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
      simp
      rintro a ha rfl
      exact outside ha
    · simp only [List.length_append, List.length_singleton]
      omega
  have lo : 2 ≤ w.length + 1 := by omega
  obtain ⟨q, msg⟩ := forwarded run w.length hi hj ai' aj' lo (by simpa using child.2.2.2)
  cases rev : w.reverse with
  | nil =>
    have hz : w.length = 0 := by simpa using congrArg List.length rev
    omega
  | cons k rest =>
    rw [parent_read _ w hd k rest rev]
    have slot := signed_slots input j ((E.state w.length).views j) (w.length + 1) q lo k
    simp [rawValue, rev, msg, slot]
