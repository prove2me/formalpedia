-- Prove2me | solution 1 for ETFA2017.irq_languages
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T01:26:26.446895+00:00
-- url     : https://prove2.me/submissions/53059405-1fa8-41af-88ea-c7472f3735ac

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

open RamadgeWonham.Shared

/-- State correspondence for the reachable product of the twelve component diagrams.
Several printed labels have the same component state. -/
def coordinates (q : Fin 38) : List Nat :=
  #[
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 2, 0, 0, 0, 1, 1, 2, 3],
    [0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 1, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 5],
    [0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 3],
    [0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 5],
    [0, 0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 7],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 3],
    [0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 5],
    [0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 0, 3],
    [0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 7],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 3],
    [0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 5],
    [0, 0, 1, 0, 2, 2, 0, 1, 0, 0, 2, 2],
    [0, 0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 7],
    [0, 0, 1, 0, 2, 2, 0, 1, 0, 1, 2, 2],
    [0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 7],
    [0, 0, 1, 1, 2, 2, 0, 1, 1, 0, 2, 4],
    [0, 0, 1, 1, 2, 2, 0, 1, 1, 1, 2, 4],
    [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 1, 0, 2, 0, 0, 0, 0, 1, 2, 0],
    [0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 1, 2],
    [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 6],
    [0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2],
    [0, 0, 1, 0, 2, 0, 2, 1, 0, 1, 1, 2],
    [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 6],
    [0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2],
    [0, 0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4],
    [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 6],
    [0, 0, 0, 1, 0, 2, 0, 1, 1, 1, 0, 4],
    [0, 0, 1, 1, 2, 0, 0, 0, 1, 0, 2, 3],
    [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 6]
  ][q.val]'q.isLt

/-- The state correspondence preserves every enabled successor and every missing edge. -/
theorem figureStep_coordinates (e : IRQEvent) (q : Fin 38) :
    (figureStep e q).map coordinates = componentStep e (coordinates q) := by
  cases e <;> revert q <;> decide

private theorem coordinate_marked (q : Fin 38) :
    componentMarked (coordinates q) = true ↔ q = 0 := by
  revert q
  decide

private theorem run_coordinates (w : List IRQEvent) (q : Fin 38) :
    irqComponents.runFrom (coordinates q) w = (irqFigure.runFrom q w).map coordinates := by
  induction w generalizing q with
  | nil => rfl
  | cons e es ih =>
    rw [CassandrasLafortune.runFrom_cons irqComponents (coordinates q) e es,
      CassandrasLafortune.runFrom_cons irqFigure q e es]
    change (componentStep e (coordinates q)).bind _ = ((figureStep e q).bind _).map _
    rw [← figureStep_coordinates]
    cases figureStep e q with
    | none => rfl
    | some r => exact ih r

private theorem endpoint_languages (o : Option (Fin 38)) :
    ((o.map coordinates).isSome = true ↔ o.isSome = true) ∧
    ((∃ q : List Nat, o.map coordinates = some q ∧ componentMarked q = true) ↔
      ∃ q : Fin 38, o = some q ∧ q = 0) := by
  cases o <;> simp [coordinate_marked]

/-- The component product and the independently transcribed Figure 11(g) have the same
generated and marked languages on every finite trace. -/
theorem _root_.solution (w : List IRQEvent) :
    (w ∈ irqComponents.L ↔ w ∈ irqFigure.L) ∧ (w ∈ irqComponents.Lm ↔ w ∈ irqFigure.Lm) := by
  have run : irqComponents.run w = (irqFigure.run w).map coordinates :=
    run_coordinates w 0
  change ((irqComponents.run w).isSome = true ↔ (irqFigure.run w).isSome = true) ∧
    ((∃ q : List Nat, irqComponents.run w = some q ∧ componentMarked q = true) ↔
      ∃ q : Fin 38, irqFigure.run w = some q ∧ q = 0)
  rw [run]
  exact endpoint_languages (irqFigure.run w)

private def irqAlphabet : List IRQEvent :=
  [.irq, .irqEntry, .irqExit, .nmiEntry, .nmiExit, .disableIRQ, .enableIRQ, .localDisable,
   .localEnable, .hwDisable, .otherHwDisable]

private def reachableIn : Nat → List (Fin 38)
  | 0 => [0]
  | k + 1 =>
    let visited := reachableIn k
    (visited ++ visited.flatMap (fun q ↦ irqAlphabet.filterMap (fun e ↦ figureStep e q))).eraseDups

private theorem reachableIn_sound (k : Nat) (q : Fin 38) (h : q ∈ reachableIn k) :
    ∃ w, irqFigure.run w = some q := by
  induction k generalizing q with
  | zero =>
    have eq : q = 0 := List.mem_singleton.mp h
    exact ⟨[], eq ▸ rfl⟩
  | succ k ih =>
    obtain old | new := List.mem_append.mp (List.mem_eraseDups.mp h)
    · exact ih _ old
    · obtain ⟨p, visited, next⟩ := List.mem_flatMap.mp new
      obtain ⟨e, _, step⟩ := List.mem_filterMap.mp next
      obtain ⟨w, hw⟩ := ih _ visited
      refine ⟨w ++ [e], ?_⟩
      rw [CassandrasLafortune.run_append_event irqFigure, hw]
      exact step

/-- All 38 printed labels are reachable, and they represent exactly 30 distinct reachable
component tuples. The reachable-set computation stabilizes within seven steps. -/
theorem irq_state_counts : irqFigure.Accessible ∧
    ((List.finRange 38).map coordinates).eraseDups.length = 30 := by
  constructor
  · have covered : ∀ q : Fin 38, q ∈ reachableIn 7 := by decide
    exact fun q ↦ reachableIn_sound 7 q (covered q)
  · decide


end ETFA2017
