-- Prove2me | solution 1 for PvsNP.PortStreamReplay.replay_tiled_visits
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:28:14.593828+00:00
-- url     : https://prove2.me/submissions/ec332f65-e5a8-4637-a2f2-38eb2963e26d

import Definitions.hex_c3.hex_7b.Def_MultiplePortTiledTrace

set_option autoImplicit false

namespace PvsNP.PortStreamReplay

open WorkBoundarySplice

variable {Port Read Q Γ K : Type} [DecidableEq Port]

variable {M : Program Port Read Q Γ} {mask : ℤ → Bool} {owner : Bool}
  {word hybrid : Word Port Read}

theorem merge_tick {a b : Cursor Port Q Γ} {scanned : Option (Port × ℕ)}
    (here : mask a.work.head = owner) (event : tick M word a = some (b, scanned))
    (agree : ∀ e ∈ scanned.toList, word e.1 e.2 = hybrid e.1 e.2)
    (outside : Cursor Port Q Γ) :
    tick M hybrid (merge mask owner a outside) = some (merge mask owner b outside, scanned) := by
  cases cmd : M a.work.state (a.work.tape a.work.head) with
  | localStep q value d =>
      simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at event
      obtain ⟨rfl, rfl⟩ := event
      simp only [merge, tick, here, if_true, cmd, Option.some.injEq, Prod.mk.injEq,
        and_true, Cursor.mk.injEq, Config.mk.injEq, true_and]
      funext z
      by_cases same : z = a.work.head
      · subst z
        simp [write, here]
      · simp [write, same]
  | read p next =>
      simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at event
      obtain ⟨rfl, rfl⟩ := event
      have input := agree (p, a.next p) (by simp)
      simp [merge, tick, here, cmd, input]
  | halt => simp [tick, cmd] at event

theorem Segment.replay {a b : Cursor Port Q Γ} {reads : List (Port × ℕ)}
    (run : Segment M word mask owner a b reads)
    (agree : ∀ e ∈ reads, word e.1 e.2 = hybrid e.1 e.2) (outside : Cursor Port Q Γ) :
    Segment M hybrid mask owner (merge mask owner a outside) (merge mask owner b outside) reads := by
  induction run with
  | refl => exact .refl _
  | next here first _ ih =>
      exact .next here (merge_tick here first (fun e he => agree e (List.mem_append_left _ he)) outside)
        (ih (fun e he => agree e (List.mem_append_right _ he)))

theorem Segment.port_bounds {a b : Cursor Port Q Γ} {reads : List (Port × ℕ)}
    (run : Segment M word mask owner a b reads) :
    (∀ p, a.next p ≤ b.next p) ∧
      ∀ e ∈ reads, a.next e.1 ≤ e.2 ∧ e.2 < b.next e.1 := by
  induction run with
  | refl => simp
  | @next a mid b scanned more _ event _ ih =>
      cases cmd : M a.work.state (a.work.tape a.work.head) with
      | localStep q value d =>
          simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at event
          obtain ⟨rfl, rfl⟩ := event
          simpa using ih
      | read p next =>
          simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at event
          obtain ⟨rfl, rfl⟩ := event
          have mono (port : Port) : a.next port ≤ (Function.update a.next p (a.next p + 1)) port := by
            by_cases same : port = p
            · subst port
              simp
            · simp [Function.update_of_ne same]
          refine ⟨fun port => (mono port).trans (ih.1 port), ?_⟩
          intro e he
          simp only [Option.toList_some, List.singleton_append, List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨le_rfl, by simpa using ih.1 p⟩
          · have hit := ih.2 e he
            exact ⟨(mono e.1).trans hit.1, hit.2⟩
      | halt => simp [tick, cmd] at event

theorem Segment.toRun {a b : Cursor Port Q Γ} {reads : List (Port × ℕ)}
    (run : Segment M word mask owner a b reads) : Run M word a b := by
  induction run with
  | refl => exact .refl
  | next _ event _ ih => exact (Relation.ReflTransGen.single ⟨_, event⟩).trans ih

omit [DecidableEq Port] in
private theorem merge_visit {n : ℕ} [DecidableEq K] (tileOf : ℤ → K) (tile : K)
    (stamps : Fin (n + 1) → Stamp Port Q) (history : K → Fin (n + 1) → ℤ → Γ)
    (point before : Fin (n + 1)) (donor : Cursor Port Q Γ)
    (aligned : donor.stamp = stamps point)
    (active : ∀ p, tileOf p = tile → donor.work.tape p = history tile point p)
    (inactive : ∀ p, tileOf p ≠ tile → history (tileOf p) before p = history (tileOf p) point p) :
    merge (fun p => decide (tileOf p = tile)) true donor (tiledCursor tileOf stamps history before) =
      tiledCursor tileOf stamps history point := by
  have a := congrArg Stamp.control aligned
  have b := congrArg Stamp.head aligned
  have c := congrArg Stamp.next aligned
  simp only [Cursor.stamp] at a b c
  simp only [merge, tiledCursor, Cursor.mk.injEq, Config.mk.injEq, a, b, c, true_and, and_true]
  funext p
  by_cases own : tileOf p = tile
  · simpa only [own, decide_true, ite_true] using active p own
  · simpa only [own, decide_false, Bool.false_eq_true, ite_false] using inactive p own

theorem checked_replay [DecidableEq K] {n : ℕ} (M : Program Port Read Q Γ)
    (tileOf : ℤ → K) (owner : Fin n → K) (stamps : Fin (n + 1) → Stamp Port Q)
    (history : K → Fin (n + 1) → ℤ → Γ) (source : Fin n → Word Port Read)
    (whole : Word Port Read)
    (frozen : ∀ i p, tileOf p ≠ owner i →
      history (tileOf p) i.castSucc p = history (tileOf p) i.succ p)
    (visit : ∀ i, ∃ (a b : Cursor Port Q Γ) (reads : List (Port × ℕ)),
      a.stamp = stamps i.castSucc ∧ b.stamp = stamps i.succ ∧
      (∀ p, tileOf p = owner i → a.work.tape p = history (owner i) i.castSucc p) ∧
      (∀ p, tileOf p = owner i → b.work.tape p = history (owner i) i.succ p) ∧
      Segment M (source i) (fun p => decide (tileOf p = owner i)) true a b reads)
    (agree : ∀ i port j, (stamps i.castSucc).next port ≤ j → j < (stamps i.succ).next port →
      source i port j = whole port j) :
    Run M whole (tiledCursor tileOf stamps history 0) (tiledCursor tileOf stamps history (Fin.last n)) := by
  let boundary := tiledCursor tileOf stamps history
  have step (i : Fin n) : Run M whole (boundary i.castSucc) (boundary i.succ) := by
    obtain ⟨a, b, reads, start, finish, insideStart, insideFinish, segment⟩ := visit i
    have readAgreement (e : Port × ℕ) (member : e ∈ reads) : source i e.1 e.2 = whole e.1 e.2 := by
      have bounds := segment.port_bounds.2 e member
      have first := congrArg (fun s : Stamp Port Q => s.next e.1) start
      have last := congrArg (fun s : Stamp Port Q => s.next e.1) finish
      exact agree i e.1 e.2 (first ▸ bounds.1) (last ▸ bounds.2)
    have replay := (segment.replay readAgreement (boundary i.castSucc)).toRun
    rw [merge_visit tileOf (owner i) stamps history i.castSucc i.castSucc a start insideStart
      (fun _ _ => rfl), merge_visit tileOf (owner i) stamps history i.succ i.castSucc b finish insideFinish
        (frozen i)] at replay
    exact replay
  have fromStart (i : Fin (n + 1)) : Run M whole (boundary 0) (boundary i) := by
    refine Fin.induction .refl (fun j previous => previous.trans (step j)) i
  exact fromStart (Fin.last n)


end PvsNP.PortStreamReplay

open PvsNP.PortStreamReplay

theorem solution {Port Read Q Γ K : Type} [DecidableEq Port] [DecidableEq K] {n : ℕ} (M : Program Port Read Q Γ)
    (tileOf : ℤ → K) (owner : Fin n → K) (stamps : Fin (n + 1) → Stamp Port Q)
    (history : K → Fin (n + 1) → ℤ → Γ) (source : Fin n → Word Port Read)
    (whole : Word Port Read)
    (frozen : ∀ i p, tileOf p ≠ owner i →
      history (tileOf p) i.castSucc p = history (tileOf p) i.succ p)
    (visit : ∀ i, ∃ (a b : Cursor Port Q Γ) (reads : List (Port × ℕ)),
      a.stamp = stamps i.castSucc ∧ b.stamp = stamps i.succ ∧
      (∀ p, tileOf p = owner i → a.work.tape p = history (owner i) i.castSucc p) ∧
      (∀ p, tileOf p = owner i → b.work.tape p = history (owner i) i.succ p) ∧
      Segment M (source i) (fun p => decide (tileOf p = owner i)) true a b reads)
    (agree : ∀ i port j, (stamps i.castSucc).next port ≤ j → j < (stamps i.succ).next port →
      source i port j = whole port j) :
    Run M whole (tiledCursor tileOf stamps history 0) (tiledCursor tileOf stamps history (Fin.last n)) := by
  exact checked_replay M tileOf owner stamps history source whole frozen visit agree

#print axioms solution
