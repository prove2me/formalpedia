-- Prove2me | solution 1 for ETFA2017.nmi_lifecycle
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T01:26:18.209455+00:00
-- url     : https://prove2.me/submissions/d94d779f-abeb-4795-a430-b6125e1323d4

import Definitions.hex_f2.hex_af.Def_CassandrasLafortune_Parallel
import Definitions.hex_9c.hex_67.Def_ETFA2017_Checker
import Definitions.hex_82.hex_21.Def_ETFA2017_IRQFigure


namespace CassandrasLafortune

open RamadgeWonham.Shared

variable {α A B C : Type}

private theorem fold_none (G : Generator α) (w : List α) :
    w.foldl (fun o e ↦ o.bind (G.δ e)) none = none := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

/-- Execute the first event, then continue from its successor if it exists. -/
theorem runFrom_cons (G : Generator α) (q : G.Q) (a : α) (w : List α) :
    G.runFrom q (a :: w) = (G.δ a q).bind (fun r ↦ G.runFrom r w) := by
  unfold Generator.runFrom
  simp only [List.foldl_cons, Option.bind_some]
  cases h : G.δ a q with
  | none => exact fold_none G w
  | some r => rfl

private theorem projected_cons {ε : Type} (G : Generator α) (f : ε → Option α)
    (q : G.Q) (e : ε) (w : List ε) :
    G.runFrom q ((e :: w).filterMap f) =
      (localStep G q (f e)).bind (fun r ↦ G.runFrom r (w.filterMap f)) := by
  cases h : f e <;> simp [h, localStep, runFrom_cons]

/-- Extending a trace by one event takes one step from the state reached by the prefix. -/
theorem run_append_event (G : Generator α) (w : List α) (a : α) :
    G.run (w ++ [a]) = (G.run w).bind (G.δ a) := by
  simp [Generator.run, Generator.runFrom, List.foldl_append]

/-- The product reaches a pair exactly when both projections reach the respective components. -/
theorem parallel_run_iff (G : Generator (A ⊕ C)) (H : Generator (B ⊕ C))
    (w : List (Event A B C)) (q : G.Q) (r : H.Q) :
    (parallel G H).run w = some (q, r) ↔
      G.run (w.filterMap Event.left) = some q ∧ H.run (w.filterMap Event.right) = some r := by
  suffices aux : ∀ (p : G.Q) (s : H.Q),
      (parallel G H).runFrom (p, s) w = some (q, r) ↔
        G.runFrom p (w.filterMap Event.left) = some q ∧
        H.runFrom s (w.filterMap Event.right) = some r from aux G.q0 H.q0
  induction w with
  | nil =>
    intro p s
    change some (p, s) = some (q, r) ↔ some p = some q ∧ some s = some r
    simp
  | cons e w ih =>
    intro p s
    rw [runFrom_cons (parallel G H) (p, s) e w, projected_cons G, projected_cons H]
    change ((do
      let p' ← localStep G p e.left
      let s' ← localStep H s e.right
      pure (p', s')) : Option (G.Q × H.Q)).bind _ = _ ↔ _
    cases localStep G p e.left <;> cases localStep H s e.right <;>
      first | exact ih _ _ | simp [Option.bind]

/-- Generated-language and marked-language characterizations for the same operational product. -/
theorem parallel_languages (G : Generator (A ⊕ C)) (H : Generator (B ⊕ C))
    (w : List (Event A B C)) :
    (w ∈ (parallel G H).L ↔ w.filterMap Event.left ∈ G.L ∧ w.filterMap Event.right ∈ H.L) ∧
    (w ∈ (parallel G H).Lm ↔ w.filterMap Event.left ∈ G.Lm ∧ w.filterMap Event.right ∈ H.Lm) := by
  constructor
  · simp only [Generator.L, Set.mem_ofPred_eq, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨q, r⟩, h⟩
      obtain ⟨hq, hr⟩ := (parallel_run_iff G H w q r).mp h
      exact ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
      exact ⟨(q, r), (parallel_run_iff G H w q r).mpr ⟨hq, hr⟩⟩
  · constructor
    · rintro ⟨⟨q, r⟩, h, hq, hr⟩
      obtain ⟨l, k⟩ := (parallel_run_iff G H w q r).mp h
      exact ⟨⟨q, l, hq⟩, ⟨r, k, hr⟩⟩
    · rintro ⟨⟨q, hq, mq⟩, ⟨r, hr, mr⟩⟩
      exact ⟨(q, r), (parallel_run_iff G H w q r).mpr ⟨hq, hr⟩, mq, mr⟩

/-- After a legal prefix, the next event fails exactly when a participant has no transition. -/
theorem first_failure_iff (G : Generator (A ⊕ C)) (H : Generator (B ⊕ C))
    (pre : List (Event A B C)) (e : Event A B C) (q : G.Q) (r : H.Q)
    (hpre : (parallel G H).run pre = some (q, r)) :
    (parallel G H).run (pre ++ [e]) = none ↔
      (∃ a, e.left = some a ∧ G.δ a q = none) ∨ (∃ b, e.right = some b ∧ H.δ b r = none) := by
  rw [run_append_event, hpre]
  cases e with
  | leftOnly a =>
    cases h : G.δ (.inl a) q <;> simp [parallel, localStep, Event.left, Event.right, h]
  | rightOnly b =>
    cases h : H.δ (.inl b) r <;> simp [parallel, localStep, Event.left, Event.right, h]
  | shared c =>
    cases hg : G.δ (.inr c) q <;> cases hh : H.δ (.inr c) r <;>
      simp [parallel, localStep, Event.left, Event.right, hg, hh]

end CassandrasLafortune


namespace ETFA2017

open CassandrasLafortune RamadgeWonham.Shared

private theorem nmi_step (q : NMIPhase) (a : NMIEvent) :
    nmiComponents.δ a q.components = (nmiFigure.δ a q).map NMIPhase.components := by
  cases q <;> cases a <;> rfl

private theorem nmi_runFrom (q : NMIPhase) (w : List NMIEvent) :
    nmiComponents.runFrom q.components w =
      (nmiFigure.runFrom q w).map NMIPhase.components := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [runFrom_cons nmiComponents q.components a w, runFrom_cons nmiFigure q a w, nmi_step]
    cases h : nmiFigure.δ a q with
    | none => rfl
    | some r => exact ih r

/-- Executing the synchronized Figures 3, 4 and 6 gives exactly the labelled run of Figure 7. -/
theorem nmi_run (w : List NMIEvent) :
    nmiComponents.run w = (nmiFigure.run w).map NMIPhase.components :=
  nmi_runFrom .idle w

private theorem enabled_head {s q : NMIPhase} {a : NMIEvent} {w : List NMIEvent}
    (h : nmiFigure.runFrom s (a :: w) = some q) : nmiFigure.δ a s ≠ none := by
  intro hn
  rw [runFrom_cons nmiFigure s a w, hn] at h
  contradiction

private theorem nmi_shape (w : List NMIEvent) (q : NMIPhase)
    (h : nmiFigure.run w = some q) : ∃ n, w = nmiCycles n ++ q.fragment := by
  cases w with
  | nil =>
    have hq : NMIPhase.idle = q := Option.some.inj h
    subst q
    exact ⟨0, rfl⟩
  | cons a w =>
    have ha := enabled_head (s := .idle) h
    have : a = .request := by cases a <;> first | rfl | exact (ha rfl).elim
    subst a
    cases w with
    | nil =>
      have hq : NMIPhase.pending = q := Option.some.inj h
      subst q
      exact ⟨0, rfl⟩
    | cons b w =>
      have hb := enabled_head (s := .pending) (a := b) (w := w) h
      have : b = .entry := by cases b <;> first | rfl | exact (hb rfl).elim
      subst b
      cases w with
      | nil =>
        have hq : NMIPhase.handling = q := Option.some.inj h
        subst q
        exact ⟨0, rfl⟩
      | cons c w =>
        have hc := enabled_head (s := .handling) (a := c) (w := w) h
        have : c = .exit := by cases c <;> first | rfl | exact (hc rfl).elim
        subst c
        obtain ⟨n, hn⟩ := nmi_shape w q h
        exact ⟨n + 1, by simp [nmiCycles, hn]⟩

private theorem nmi_run_cycles (n : Nat) (q : NMIPhase) :
    nmiFigure.run (nmiCycles n ++ q.fragment) = some q := by
  induction n with
  | zero => cases q <;> rfl
  | succ n ih => exact ih

/-- The exact partial cycle at the end of a legal word determines its reached phase. -/
theorem nmi_phase_iff (w : List NMIEvent) (q : NMIPhase) :
    nmiFigure.run w = some q ↔ ∃ n, w = nmiCycles n ++ q.fragment := by
  constructor
  · exact nmi_shape w q
  · rintro ⟨n, rfl⟩
    exact nmi_run_cycles n q

/-- Figure 7 agrees with the component product on every run. The generated words end in
one of the three cycle fragments and the marked words end after exactly complete cycles. -/
private theorem nmi_fragments (w : List NMIEvent) :
    nmiComponents.run w = (nmiFigure.run w).map NMIPhase.components ∧
    (w ∈ nmiComponents.L ↔ ∃ n q, w = nmiCycles n ++ NMIPhase.fragment q) ∧
    (w ∈ nmiComponents.Lm ↔ ∃ n, w = nmiCycles n) := by
  refine ⟨nmi_run w, ?_, ?_⟩
  · change (nmiComponents.run w).isSome = true ↔ _
    rw [nmi_run]
    constructor
    · intro h
      cases hr : nmiFigure.run w with
      | none => rw [hr] at h; contradiction
      | some q =>
        obtain ⟨n, hn⟩ := (nmi_phase_iff w q).mp hr
        exact ⟨n, q, hn⟩
    · rintro ⟨n, q, rfl⟩
      simp [nmi_run_cycles]
  · change (∃ p, nmiComponents.run w = some p ∧ p ∈ nmiComponents.Qm) ↔ _
    rw [nmi_run]
    constructor
    · rintro ⟨p, hp, hm⟩
      cases hr : nmiFigure.run w with
      | none => rw [hr] at hp; contradiction
      | some q =>
        rw [hr] at hp
        have hqp : q.components = p := Option.some.inj hp
        subst p
        have hq : q = .idle := by cases q <;> first | rfl | exact (Bool.noConfusion hm.2)
        subst q
        simpa [NMIPhase.fragment] using (nmi_phase_iff w .idle).mp hr
    · rintro ⟨n, rfl⟩
      have hr := nmi_run_cycles n .idle
      rw [show NMIPhase.idle.fragment = [] from rfl, List.append_nil] at hr
      exact ⟨NMIPhase.idle.components, by rw [hr]; rfl, ⟨⟨trivial, rfl⟩, rfl⟩⟩

private theorem nmi_cycles_snoc (n : Nat) :
    nmiCycles (n + 1) = nmiCycles n ++ [.request, .entry, .exit] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun w ↦ .request :: .entry :: .exit :: w) ih

private theorem nmi_prefix_fragments (w : List NMIEvent) :
    (∃ k, List.IsPrefix w (nmiCycles k)) ↔ ∃ n q, w = nmiCycles n ++ NMIPhase.fragment q := by
  constructor
  · rintro ⟨k, rest, hw⟩
    have hk := nmi_run_cycles k .idle
    rw [show NMIPhase.idle.fragment = [] from rfl, List.append_nil, ← hw] at hk
    cases hr : nmiFigure.run w with
    | some q =>
      obtain ⟨n, h⟩ := (nmi_phase_iff w q).mp hr
      exact ⟨n, q, h⟩
    | none =>
      have absorb (s : List NMIEvent) :
          s.foldl (fun (o : Option NMIPhase) e ↦ o.bind (nmiFigure.δ e)) none = none := by
        induction s with
        | nil => rfl
        | cons _ _ ih => exact ih
      have concat : nmiFigure.run (w ++ rest) =
          rest.foldl (fun o e ↦ o.bind (nmiFigure.δ e)) (nmiFigure.run w) :=
        List.foldl_append
      rw [concat, hr] at hk
      have : (none : Option NMIPhase) = some .idle := (absorb rest).symm.trans hk
      contradiction
  · rintro ⟨n, q, rfl⟩
    refine ⟨n + 1, ?_⟩
    rw [nmi_cycles_snoc]
    cases q with
    | idle => exact ⟨[.request, .entry, .exit], by simp [NMIPhase.fragment]⟩
    | pending => exact ⟨[.entry, .exit], by simp [NMIPhase.fragment]⟩
    | handling => exact ⟨[.exit], by simp [NMIPhase.fragment]⟩

/-- The component product realizes Figure 7. Its generated language is the prefixes of
repeated request–entry–exit cycles. Its marked language is the complete cycles. -/
theorem _root_.solution (w : List NMIEvent) :
    nmiComponents.run w = (nmiFigure.run w).map NMIPhase.components ∧
    (w ∈ nmiComponents.L ↔ ∃ n, List.IsPrefix w (nmiCycles n)) ∧
    (w ∈ nmiComponents.Lm ↔ ∃ n, w = nmiCycles n) := by
  obtain ⟨hr, hL, hm⟩ := nmi_fragments w
  exact ⟨hr, hL.trans (nmi_prefix_fragments w).symm, hm⟩

end ETFA2017
