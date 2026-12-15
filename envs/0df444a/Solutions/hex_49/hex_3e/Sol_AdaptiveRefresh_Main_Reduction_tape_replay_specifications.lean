-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.tape_replay_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:17:39.29682+00:00
-- url     : https://prove2.me/submissions/ee3a613e-6155-408b-8763-7240966b5b2c

import Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

open private frameFields replayHit replayHit_exists from Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay

namespace AdaptiveRefresh.Main.Reduction

private instance : BorelSpace (List ℝ) := ⟨rfl⟩

private instance : BorelSpace (List ℕ) := ⟨rfl⟩

private theorem continuous_listLookup (i : ℕ) :
    Continuous (fun l : List ℝ => l[i]?.getD 0) := by
  induction i with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact tendsto_fst
  | succ i ih =>
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨a,l⟩)
    · rw [ContinuousAt, nhds_nil]
      exact tendsto_pure_nhds _ _
    · rw [ContinuousAt, List.tendsto_cons_iff]
      exact Tendsto.comp (ih.continuousAt (x := l)) tendsto_snd

theorem measurable_replayTape : Measurable replayTape := by
  apply measurable_pi_iff.mpr
  intro i
  exact (continuous_listLookup i).measurable.comp (measurable_snd.comp measurable_snd)

theorem replayTape_visible (hist : History) (i : ℕ) (hi : i < hist.2.2.length) :
    replayTape hist i = hist.2.2[i] := by simp [replayTape, hi]

theorem onlineStep_visibleTape (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω ν : ℕ → ℝ) (s : InteractionState) :
    let f := onlineStep P n m b T ε G dec S
    s.history.2.2.length ≤ (f ω s).history.2.2.length ∧
      ((∀ i < (f ω s).history.2.2.length, ω i = ν i) → f ω s = f ν s) := by
  classical
  dsimp only
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, inactive]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => exact ⟨le_rfl, fun _ => rfl⟩
    | some op =>
      cases op with
      | uniform dst =>
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        refine ⟨by omega, fun h => ?_⟩
        rw [h s.history.2.2.length (by omega)]
      | yield =>
        dsimp only
        split
        · exact ⟨le_rfl, fun _ => rfl⟩
        · split <;> exact ⟨le_rfl, fun _ => rfl⟩
      | _ => exact ⟨le_rfl, fun _ => rfl⟩

theorem onlineStep_draws (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length] := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, inactive]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => exact Or.inl rfl
    | some op =>
      cases op with
      | uniform => exact Or.inr rfl
      | yield =>
        dsimp only
        split
        · exact Or.inl rfl
        · split <;> exact Or.inl rfl
      | _ => exact Or.inl rfl

theorem interaction_draws (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ) :
    let l := (interaction P n m b T ε G dec S ω k).history.2.2
    ∀ i < l.length, l[i]? = some (ω i) := by
  induction k with
  | zero => simp [interaction]
  | succ k ih =>
    let q := interaction P n m b T ε G dec S ω k
    simp only [interaction, Function.iterate_succ_apply']
    change ∀ i < (onlineStep P n m b T ε G dec S ω q).history.2.2.length,
      (onlineStep P n m b T ε G dec S ω q).history.2.2[i]? = some (ω i)
    rcases onlineStep_draws P n m b T ε G dec S ω q with h | h
    · rw [h]
      exact ih
    · rw [h]
      intro i hi
      by_cases hlt : i < q.history.2.2.length
      · rw [List.getElem?_append_left hlt]
        exact ih i hlt
      · have heq : i = q.history.2.2.length := by simp at hi; omega
        simp [heq]

theorem replayIndex_spec (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j) : isMatch h (replayIndex isMatch h) := by
  classical
  exact (Nat.find_spec (replayHit_exists isMatch h)).elim id (fun hf => (hf.2 hit).elim)

theorem measurable_childYieldCount : Measurable childYieldCount := by
  have hc : Continuous (fun ns : List ℕ => countRecordedYields ns.length ns) :=
    continuous_of_discreteTopology
  exact hc.measurable.comp measurable_fst

private theorem framePayload_length (G : Graph) :
    (G.flatMap fun e => [e.id,e.u,e.v]).length = 3*G.length := by
  induction G with
  | nil => simp
  | cons e es ih => simp [ih, Nat.mul_succ]

theorem countRecordedYields_last (fuel work : ℕ) (G : Graph) :
    countRecordedYields (fuel+1) (frameFields work G) = 1 := by
  unfold frameFields
  rw [countRecordedYields, ← framePayload_length G, List.drop_length]

theorem countRecordedYields_insert (fuel work id u v : ℕ) (G : Graph) (rest : List ℕ) :
    countRecordedYields (fuel+1) (frameFields work G ++ [0,id,u,v] ++ rest) =
      1 + countRecordedYields fuel rest := by
  simp [frameFields, countRecordedYields, ← framePayload_length G, List.append_assoc]

theorem countRecordedYields_delete (fuel work id : ℕ) (G : Graph) (rest : List ℕ) :
    countRecordedYields (fuel+1) (frameFields work G ++ [1,id] ++ rest) =
      1 + countRecordedYields fuel rest := by
  simp [frameFields, countRecordedYields, ← framePayload_length G, List.append_assoc]

theorem RecordedUpdatePrefix.append {k l : ℕ} {xs ys : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (hy : RecordedUpdatePrefix l ys) :
    RecordedUpdatePrefix (k+l) (xs++ys) := by
  induction hx with
  | empty => simpa using hy
  | insert work G id u v _ ih =>
    simpa only [List.append_assoc,Nat.succ_add] using RecordedUpdatePrefix.insert work G id u v ih
  | delete work G id _ ih =>
    simpa only [List.append_assoc,Nat.succ_add] using RecordedUpdatePrefix.delete work G id ih

theorem RecordedUpdatePrefix.snocInsert {k : ℕ} {xs : List ℕ} (hx : RecordedUpdatePrefix k xs)
    (work : ℕ) (G : Graph) (id u v : ℕ) :
    RecordedUpdatePrefix (k+1) (xs ++ frameFields work G ++ [0,id,u,v]) := by
  simpa only [List.append_nil,List.append_assoc] using
    hx.append (RecordedUpdatePrefix.insert work G id u v RecordedUpdatePrefix.empty)

theorem RecordedUpdatePrefix.snocDelete {k : ℕ} {xs : List ℕ} (hx : RecordedUpdatePrefix k xs)
    (work : ℕ) (G : Graph) (id : ℕ) :
    RecordedUpdatePrefix (k+1) (xs ++ frameFields work G ++ [1,id]) := by
  simpa only [List.append_nil,List.append_assoc] using
    hx.append (RecordedUpdatePrefix.delete work G id RecordedUpdatePrefix.empty)

private theorem RecordedUpdatePrefix.length_ge {k : ℕ} {xs : List ℕ}
    (hx : RecordedUpdatePrefix k xs) : k ≤ xs.length := by
  induction hx with
  | empty => rfl
  | insert _ _ _ _ _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | delete _ _ _ _ ih => simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem RecordedUpdatePrefix.count_snocFrame {k : ℕ} {xs : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (fuel work : ℕ) (G : Graph) (hfuel : k+1 ≤ fuel) :
    countRecordedYields fuel (xs ++ frameFields work G) = k+1 := by
  induction hx generalizing fuel with
  | empty =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simpa only [List.nil_append] using countRecordedYields_last f work G
  | @insert tw old id u v n tail ht ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [List.append_assoc _ tail, countRecordedYields_insert, ih f (by omega)]
    omega
  | @delete tw old id n tail ht ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [List.append_assoc _ tail, countRecordedYields_delete, ih f (by omega)]
    omega

theorem childYieldCount_preYieldHistory {s : InteractionState}
    (h : RecordedUpdatePrefix s.outputs.length s.history.1) :
    childYieldCount (preYieldHistory s) = s.outputs.length+1 := by
  have hFrame : (preYieldHistory s).1 = s.history.1 ++ frameFields (s.work+1) (readOutput s.machine) := by
    simp [preYieldHistory,frameFields,List.append_assoc]
  unfold childYieldCount
  rw [hFrame]
  apply h.count_snocFrame
  have hl := h.length_ge
  simp [frameFields]
  omega

theorem onlineStep_liveYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (horizon : s.outputs.length+1 < T+1) (G' : Graph)
    (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G') :
    let h := preYieldHistory s
    let msg := S h
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        G := G'
        message := msg
        history := (h.1 ++ msg.1,h.2.1 ++ msg.2,h.2.2)} := by
  have ht : ¬T+1 ≤ s.outputs.length+1 := Nat.not_le_of_lt horizon
  dsimp only [preYieldHistory] at hdelivered ⊢
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch,
    List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ht,hdelivered]

theorem onlineStep_yield_outputs (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield) :
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] := by
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch]
  split
  · rfl
  · split <;> rfl

theorem onlineStep_nonYield_fields (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield) :
    let u := onlineStep P n m b T ε G dec S ω s
    u.G = s.G ∧ u.work = s.work+1 ∧ u.outputs = s.outputs ∧
      u.message = s.message ∧ u.history.1 = s.history.1 := by
  cases op <;> simp [onlineStep,hd,hh,hfetch] at hny ⊢

theorem RecordedUpdatePrefix.after_liveYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : RecordedUpdatePrefix s.outputs.length s.history.1)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some .yield) (horizon : s.outputs.length+1 < T+1)
    (G' : Graph) (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G')
    (hshape : (∃ i u v, (S (preYieldHistory s)).1 = [0,i,u,v]) ∨
      ∃ i, (S (preYieldHistory s)).1 = [1,i]) :
    let t := onlineStep P n m b T ε G dec S ω s
    RecordedUpdatePrefix t.outputs.length t.history.1 := by
  dsimp only
  rw [onlineStep_liveYield P n m b T ε G dec S ω s hd hh hf horizon G' hdelivered]
  have hFrame : (preYieldHistory s).1 = s.history.1 ++ frameFields (s.work+1) (readOutput s.machine) := by
    simp [preYieldHistory,frameFields,List.append_assoc]
  change RecordedUpdatePrefix (s.outputs ++ [_]).length ((preYieldHistory s).1 ++ (S (preYieldHistory s)).1)
  rw [hFrame,List.length_append]
  rcases hshape with ⟨i,u,v,hm⟩ | ⟨i,hm⟩
  · rw [hm]
    exact h.snocInsert (s.work+1) (readOutput s.machine) i u v
  · rw [hm]
    exact h.snocDelete (s.work+1) (readOutput s.machine) i

theorem onlineStep_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,inactive]
  · simp only [onlineStep,if_neg inactive]
    cases hf : P[s.machine.pc]? with
    | none => simp
    | some op =>
      cases op <;> simp
      split
      · simp
      · split <;> simp

theorem interaction_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    exact ih.trans (onlineStep_outputs_prefix P n m b T ε G dec S ω _)

theorem interaction_after_inactive (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true) :
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω j) = _
    rw [ih]
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω i) =
      interaction P n m b T ε G dec S ω i
    simp [onlineStep,hinactive]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (Measurable replayTape) ∧
  (∀ (hist : History) (i : ℕ) (hi : i < hist.2.2.length),
    replayTape hist i = hist.2.2[i]) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω ν : ℕ → ℝ) (s : InteractionState),
    let f := onlineStep P n m b T ε G dec S
    s.history.2.2.length ≤ (f ω s).history.2.2.length ∧
      ((∀ i < (f ω s).history.2.2.length, ω i = ν i) → f ω s = f ν s)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length]) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ),
    let l := (interaction P n m b T ε G dec S ω k).history.2.2
    ∀ i < l.length, l[i]? = some (ω i)) ∧
  (∀ (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j),
    isMatch h (replayIndex isMatch h)) ∧
  (Measurable childYieldCount) ∧
  (∀ {k l : ℕ} {xs ys : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (hy : RecordedUpdatePrefix l ys),
    RecordedUpdatePrefix (k+l) (xs++ys)) ∧
  (∀ {s : InteractionState}
    (h : RecordedUpdatePrefix s.outputs.length s.history.1),
    childYieldCount (preYieldHistory s) = s.outputs.length+1) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (horizon : s.outputs.length+1 < T+1) (G' : Graph)
    (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G'),
    let h := preYieldHistory s
    let msg := S h
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        G := G'
        message := msg
        history := (h.1 ++ msg.1,h.2.1 ++ msg.2,h.2.2)}) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield),
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield),
    let u := onlineStep P n m b T ε G dec S ω s
    u.G = s.G ∧ u.work = s.work+1 ∧ u.outputs = s.outputs ∧
      u.message = s.message ∧ u.history.1 = s.history.1) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j),
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true),
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i) :=
  ⟨@measurable_replayTape,
    @replayTape_visible,
    @onlineStep_visibleTape,
    @onlineStep_draws,
    @interaction_draws,
    @replayIndex_spec,
    @measurable_childYieldCount,
    @RecordedUpdatePrefix.append,
    @childYieldCount_preYieldHistory,
    @onlineStep_liveYield,
    @onlineStep_yield_outputs,
    @onlineStep_nonYield_fields,
    @onlineStep_outputs_prefix,
    @interaction_outputs_prefix,
    @interaction_after_inactive⟩

#print axioms solution
