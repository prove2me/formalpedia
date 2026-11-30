-- Prove2me | solution 1 for DOPriorityQueue.Construction.Supplement.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-29T22:00:44.410859+00:00
-- url     : https://prove2.me/submissions/6dbb21c6-a9f5-4459-90cb-ff4ead494eae

import Definitions.hex_b3.hex_a5.Def_DOPriorityQueue_Construction_Supplement_Opaque

set_option autoImplicit false

section RoutingCorePacket
namespace DOPriorityQueue.Construction.Supplement.Routing

abbrev Symbol (M : Nat) := Fin (M + 2)

def label {w : Nat} : Option (RAM.Cell w Nat) → Option Nat
  | some (.ball b) => some b
  | _ => none

def Fits {w M : Nat} (s : Fin M → Option (RAM.Cell w Nat)) (L : List Nat) : Prop :=
  ∀ i b, label (s i) = some b → b ∈ L

structure Decoder (w : Nat) where
  residents : List Nat
  labels : BitVec w → Option Nat

def Covers {w M : Nat} (s : OpaqueState w M) (d : Decoder w) : Prop :=
  d.residents.Nodup ∧ d.residents.length ≤ M ∧ Fits s.client d.residents ∧
    ∀ address, d.labels address = label (s.server address)

def seed (w : Nat) : Decoder w := ⟨[], fun _ => none⟩

theorem covers_initial {w M : Nat} (Q : OpaqueProgram w M) : Covers (opaqueInitial Q) (seed w) := by
  refine ⟨by simp [seed], by simp [seed], ?_, ?_⟩
  · intro i b
    cases hi : Q.initialClient i <;> simp [opaqueInitial, hi, label]
  · intro a
    cases hi : Q.initialServer a <;> simp [opaqueInitial, seed, hi, label]

def addLabel (L : List Nat) : Option Nat → List Nat
  | none => L
  | some b => if b ∈ L then L else b :: L

theorem addLabel_old (L : List Nat) (o : Option Nat) : L ⊆ addLabel L o := by
  cases o with
  | none => exact fun _ h => h
  | some b => simp only [addLabel]; split <;> simp_all [List.subset_def]

theorem addLabel_new (L : List Nat) (b : Nat) : b ∈ addLabel L (some b) := by
  by_cases h : b ∈ L <;> simp [addLabel, h]

theorem addLabel_nodup {L : List Nat} (h : L.Nodup) (o : Option Nat) : (addLabel L o).Nodup := by
  cases o with
  | none => exact h
  | some b => by_cases hb : b ∈ L <;> simp [addLabel, hb, h]

theorem addLabel_length (L : List Nat) (o : Option Nat) : (addLabel L o).length ≤ L.length + 1 := by
  cases o with
  | none => simp [addLabel]
  | some b => by_cases hb : b ∈ L <;> simp [addLabel, hb]

def trim {M : Nat} (L : List Nat) (i : Symbol M) : List Nat :=
  if M < L.length then L.eraseIdx i.val else L

theorem trim_choice {w M : Nat} (s : Fin M → Option (RAM.Cell w Nat)) (L : List Nat)
    (hn : L.Nodup) (hs : Fits s L) (hlen : L.length ≤ M+1) :
    ∃ c : Symbol M, (trim L c).Nodup ∧ (trim L c).length ≤ M ∧ Fits s (trim L c) := by
  by_cases h : M < L.length
  · let held := (Finset.univ : Finset (Fin M)).image (fun j => label (s j))
    have hheld : held.card ≤ M := Finset.card_image_le.trans_eq (by simp)
    have hnames : (L.toFinset.image some).card = L.length := by
      rw [Finset.card_image_of_injective _ (Option.some_injective Nat), List.toFinset_card_of_nodup hn]
    obtain ⟨o, ho, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := held) (t := L.toFinset.image some) (by omega)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb)
    let c : Symbol M := ⟨j, by omega⟩
    refine ⟨c, ?_, ?_, ?_⟩
    · simp [trim, h, hn.eraseIdx c.val]
    · simpa [trim, h, c, List.length_eraseIdx_of_lt hj] using (show L.length - 1 ≤ M by omega)
    · intro slot a ha
      obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp (hs slot a ha)
      have hkj : k ≠ j := by
        intro eq; subst k
        have hab : a = b := hka.symm.trans hjb
        exact hnot (Finset.mem_image.mpr ⟨slot, by simp, ha.trans (congrArg some hab)⟩)
      simp only [trim, if_pos h, c, List.mem_eraseIdx_iff_getElem?]
      exact ⟨k, hkj, by simp [List.getElem?_eq_getElem hk, hka]⟩
  · exact ⟨0, by simpa [trim,h] using hn, by simpa [trim,h] using (Nat.le_of_not_lt h), by simpa [trim,h] using hs⟩

theorem eval_label {w M : Nat} (s : Fin M → Option (RAM.Cell w Nat))
    (input : Option Nat) (e : SlotExpression w M) (b : Nat)
    (h : label (evalSlot s input e) = some b) :
    (∃ i, label (s i) = some b) ∨ input = some b := by
  cases e with
  | vacant => simp [evalSlot, label] at h
  | numeric x => simp [evalSlot, label] at h
  | resident i => exact Or.inl ⟨i, h⟩
  | arriving =>
    cases input <;> simp_all [evalSlot, label]

theorem fits_update {w M : Nat} (s : Fin M → Option (RAM.Cell w Nat))
    (update : Fin M → SlotExpression w M) (input : Option Nat) (L : List Nat)
    (hs : Fits s L) (hin : ∀ b, input = some b → b ∈ L) :
    Fits (fun i => evalSlot s input (update i)) L := by
  intro i b he
  rcases eval_label s input (update i) b he with ⟨j,hj⟩ | hb
  · exact hs j b hj
  · exact hin b hb

theorem choose_label {M : Nat} (L : List Nat) (hlen : L.length ≤ M) (o : Option Nat)
    (ho : ∀ x, o = some x → x ∈ L) : ∃ c : Symbol M, L[c.val]? = o := by
  cases o with
  | none =>
    refine ⟨⟨M, by omega⟩, ?_⟩
    exact List.getElem?_eq_none_iff.mpr hlen
  | some x =>
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (ho x rfl)
    exact ⟨⟨i, by omega⟩, by simp [List.getElem?_eq_getElem hi, he]⟩

theorem fits_read {w M : Nat} (s : Fin M → Option (RAM.Cell w Nat))
    (i : Fin M) (value : Option (RAM.Cell w Nat)) (L : List Nat) (hs : Fits s L) :
    Fits (Function.update s i value) (addLabel L (label value)) := by
  intro j b h
  by_cases e : j = i
  · subst j
    rw [Function.update_self] at h
    rw [h]
    exact addLabel_new L b
  · rw [Function.update_of_ne e] at h
    exact addLabel_old L _ (hs j b h)

end DOPriorityQueue.Construction.Supplement.Routing
end RoutingCorePacket

section RoutingCallsPacket
namespace DOPriorityQueue.Construction.Supplement.Routing

inductive Event (w : Nat) where
  | arrive (token : Nat)
  | read (address : BitVec w)
  | write (address : BitVec w)
  | emit

def probeEvent {w : Nat} (p : RAM.Probe w) : Event w :=
  if p.write then .write p.address else .read p.address

def endEvents (w : Nat) (emit : Bool) : List (Event w) :=
  if emit then [.emit] else []

def answerLabel : Answer Nat → Option Nat
  | .extracted (some (_, b)) => some b
  | _ => none

def afterAdd {w M : Nat} (d : Decoder w) (input : Option Nat) (c : Symbol M) : Decoder w :=
  {d with residents := trim (addLabel d.residents input) c}

def decodeStep {w M : Nat} (e : Event w) (c : Symbol M) (d : Decoder w) :
    Decoder w × Option Nat :=
  match e with
  | .arrive b => (afterAdd d (some b) c, none)
  | .read a => (afterAdd d (d.labels a) c, none)
  | .write a => ({ d with labels := Function.update d.labels a d.residents[c.val]? }, none)
  | .emit => (d, d.residents[c.val]?)

def decode {w M : Nat} : List (Event w) → List (Symbol M) → Decoder w → Decoder w × List Nat
  | e :: es, c :: cs, d =>
    let next := decodeStep e c d
    let rest := decode es cs next.1
    (rest.1, next.2.toList ++ rest.2)
  | _, _, d => (d, [])

theorem decode_append {w M : Nat} (es ts : List (Event w)) (xs ys : List (Symbol M))
    (d : Decoder w) (h : xs.length = es.length) :
    decode (es ++ ts) (xs ++ ys) d =
      let r := decode es xs d
      let s := decode ts ys r.1
      (s.1, r.2 ++ s.2) := by
  induction es generalizing xs d with
  | nil => cases xs <;> simp_all [decode]
  | cons e es ih =>
    cases xs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, decode]
      rw [ih cs (decodeStep e c d).1 h]
      simp [List.append_assoc]

theorem covers_local {w M : Nat} (s : OpaqueState w M) (d : Decoder w)
    (hd : Covers s d) (u : Fin M → SlotExpression w M) :
    Covers {s with client := fun i => evalSlot s.client none (u i)} d :=
  ⟨hd.1, hd.2.1, fits_update _ _ _ _ hd.2.2.1 (by simp), hd.2.2.2⟩

theorem covers_enter_insert {w M : Nat} (Q : OpaqueProgram w M) (s : OpaqueState w M)
    (d : Decoder w) (hd : Covers s d) (p b : Nat) :
    ∃ c : Symbol M, Covers (opaqueEnter Q s (.insert p b)) (decodeStep (.arrive b) c d).1 := by
  let L := addLabel d.residents (some b)
  have hsub : Fits s.client L := fun i a ha => addLabel_old _ _ (hd.2.2.1 i a ha)
  have hfit : Fits (opaqueEnter Q s (.insert p b)).client L := by
    apply fits_update _ _ _ _ hsub
    intro a ha
    exact Option.some.inj ha ▸ addLabel_new d.residents b
  obtain ⟨c, hnd, hsize, hs⟩ := trim_choice _ _ (addLabel_nodup hd.1 _)
    hfit ((addLabel_length _ _).trans (Nat.add_le_add_right hd.2.1 1))
  exact ⟨c, hnd, hsize, hs, hd.2.2.2⟩

theorem covers_read {w M : Nat} (s : OpaqueState w M) (d : Decoder w) (hd : Covers s d)
    (a : BitVec w) (j : Fin M) (u : Fin M → SlotExpression w M) :
    ∃ c : Symbol M,
      Covers {s with client := fun i => evalSlot (Function.update s.client j (s.server a)) none (u i)}
        (decodeStep (.read a) c d).1 := by
  let changed := Function.update s.client j (s.server a)
  let L := addLabel d.residents (d.labels a)
  have hl : Fits changed L := by
    dsimp [L, changed]
    rw [hd.2.2.2 a]
    exact fits_read s.client j _ _ hd.2.2.1
  have hs := fits_update changed u none L hl (by simp)
  obtain ⟨c,hnd,hsize,hfit⟩ := trim_choice _ L (addLabel_nodup hd.1 _) hs
    ((addLabel_length _ _).trans (Nat.add_le_add_right hd.2.1 1))
  exact ⟨c, hnd, hsize, hfit, hd.2.2.2⟩

theorem covers_write {w M : Nat} (s : OpaqueState w M) (d : Decoder w) (hd : Covers s d)
    (a : BitVec w) (value : SlotExpression w M) (u : Fin M → SlotExpression w M) :
    ∃ c : Symbol M, Covers
      { client := fun i => evalSlot s.client none (u i),
        server := Function.update s.server a (evalSlot s.client none value) }
      (decodeStep (.write a) c d).1 := by
  obtain ⟨c, hc⟩ := choose_label d.residents hd.2.1 (label (evalSlot s.client none value)) (by
    intro x hx
    rcases eval_label _ _ _ _ hx with ⟨i, hi⟩ | h
    · exact hd.2.2.1 i x hi
    · simp at h)
  refine ⟨c, hd.1, hd.2.1, fits_update _ _ _ _ hd.2.2.1 (by simp), ?_⟩
  intro z
  change Function.update d.labels a d.residents[c.val]? z = label (Function.update s.server a _ z)
  by_cases he : z = a
  · subst z
    simpa only [Function.update_self] using hc
  · simp only [Function.update_of_ne he]
    exact hd.2.2.2 z

theorem encode_end {w M : Nat} (s : OpaqueState w M) (d : Decoder w) (hd : Covers s d)
    (a : Answer Nat) (emit : Bool) (ha : ∀ b, answerLabel a = some b → b ∈ d.residents) :
    ∃ cs : List (Symbol M), cs.length = (endEvents w emit).length ∧
      decode (endEvents w emit) cs d = (d, if emit then (answerLabel a).toList else []) := by
  cases emit with
  | false => exact ⟨[], by simp [endEvents], by simp [endEvents, decode]⟩
  | true =>
    obtain ⟨c, hc⟩ := choose_label d.residents hd.2.1 _ ha
    exact ⟨[c], by simp [endEvents], by simp [endEvents, decode, decodeStep, hc]⟩

theorem encode_call {w M : Nat} (Q : OpaqueProgram w M) (fuel : Nat)
    (s : OpaqueState w M) (coins : List (BitVec w)) (r : OpaqueCall w M)
    (hr : opaqueCall Q fuel s coins = some r) (d : Decoder w) (hd : Covers s d) (emit : Bool) :
    ∃ (cs : List (Symbol M)) (after : Decoder w),
      cs.length = r.probes.length + (endEvents w emit).length ∧ Covers r.state after ∧
      decode (r.probes.map probeEvent ++ endEvents w emit) cs d =
        (after, if emit then (answerLabel r.answer).toList else []) := by
  induction fuel generalizing s coins r d with
  | zero => simp [opaqueCall] at hr
  | succ fuel ih =>
    cases coins with
    | nil => simp [opaqueCall] at hr
    | cons coin coins =>
      rw [opaqueCall] at hr
      cases hact : Q.action (fun i => viewCell (s.client i)) coin with
      | «local» update =>
        rw [hact] at hr
        exact ih _ _ _ hr d (covers_local s d hd update)
      | read addr dst update =>
        rw [hact] at hr
        let s' : OpaqueState w M := {s with client := fun i => evalSlot (Function.update s.client dst (s.server addr)) none (update i)}
        cases hk : opaqueCall Q fuel s' coins with
        | none => change (_ >>= _) = _ at hr; rw [hk] at hr; contradiction
        | some t =>
          change (_ >>= _) = _ at hr
          rw [hk] at hr
          simp [Option.pure_def] at hr
          subst r
          obtain ⟨c, hc⟩ := covers_read s d hd addr dst update
          obtain ⟨cs, after, hl, hcover, hdecode⟩ := ih s' coins t hk _ hc
          refine ⟨c::cs, after, by simp [hl]; omega, hcover, ?_⟩
          simpa [probeEvent, decode, decodeStep] using hdecode
      | write addr value update =>
        rw [hact] at hr
        let s' : OpaqueState w M := ⟨(fun i => evalSlot s.client none (update i)), Function.update s.server addr (evalSlot s.client none value)⟩
        cases hk : opaqueCall Q fuel s' coins with
        | none => change (_ >>= _) = _ at hr; rw [hk] at hr; contradiction
        | some t =>
          change (_ >>= _) = _ at hr
          rw [hk] at hr
          simp [Option.pure_def] at hr
          subst r
          obtain ⟨c, hc⟩ := covers_write s d hd addr value update
          obtain ⟨cs, after, hl, hcover, hdecode⟩ := ih s' coins t hk _ hc
          refine ⟨c::cs, after, by simp [hl]; omega, hcover, ?_⟩
          simpa [probeEvent, decode, decodeStep] using hdecode
      | inserted =>
        rw [hact] at hr
        simp only [Option.pure_def, Option.some.injEq] at hr
        subst r
        obtain ⟨cs, hl, hdec⟩ := encode_end s d hd .inserted emit (by simp [answerLabel])
        exact ⟨cs, d, by simpa using hl, hd, by simpa using hdec⟩
      | empty =>
        rw [hact] at hr
        simp only [Option.pure_def, Option.some.injEq] at hr
        subst r
        obtain ⟨cs, hl, hdec⟩ := encode_end s d hd (.extracted none) emit (by simp [answerLabel])
        exact ⟨cs, d, by simpa using hl, hd, by simpa using hdec⟩
      | output priority src =>
        rw [hact] at hr
        cases hsrc : s.client src with
        | none => simp [hsrc] at hr
        | some cell =>
          cases cell with
          | word data => simp [hsrc] at hr
          | ball b =>
            simp [hsrc] at hr
            subst r
            have hb := hd.2.2.1 src b (by simp [hsrc,label])
            obtain ⟨cs, hl, hdec⟩ := encode_end s d hd (.extracted (some (priority,b))) emit (by
              intro x hx
              simpa [answerLabel] using (fun he : b = x => he ▸ hb) (by simpa [answerLabel] using hx))
            exact ⟨cs, d, by simpa using hl, hd, by simpa using hdec⟩

end DOPriorityQueue.Construction.Supplement.Routing
end RoutingCallsPacket

section RoutingHistoriesPacket
namespace DOPriorityQueue.Construction.Supplement.Routing

def opLabel : Operation Nat → Option Nat
  | .insert _ b => some b
  | .extractMin => none

def startEvents (w : Nat) (o : Option Nat) : List (Event w) :=
  (o.map Event.arrive).toList

def callEvents {w : Nat} (o : Option Nat) (v : List (RAM.Probe w)) : List (Event w) :=
  startEvents w o ++ (v.map probeEvent ++ endEvents w o.isNone)

def events {w : Nat} : List (Option Nat) → RAM.Trace w → List (Event w)
  | o :: os, p :: ps => callEvents o p ++ events os ps
  | _, _ => []

def selected : List (Option Nat) → List (Answer Nat) → List Nat
  | o :: os, a :: as => (if o.isNone then (answerLabel a).toList else []) ++ selected os as
  | _, _ => []

theorem callEvents_length {w : Nat} (o : Option Nat) (v : List (RAM.Probe w)) :
    (callEvents o v).length = v.length + 1 := by
  cases o <;> simp [callEvents, startEvents, endEvents] <;> omega

theorem events_length {w : Nat} (os : List (Option Nat)) (ps : RAM.Trace w) :
    (events os ps).length ≤ probeCount ps + os.length := by
  induction os generalizing ps with
  | nil => simp [events]
  | cons o os ih =>
    cases ps with
    | nil => simp [events]
    | cons p ps =>
      simp only [events, List.length_append, callEvents_length, probeCount, List.flatten_cons,
        List.length_cons] at *
      have h := ih ps
      omega

theorem encode_enter {w M : Nat} (Q : OpaqueProgram w M) (s : OpaqueState w M)
    (d : Decoder w) (hd : Covers s d) (op : Operation Nat) :
    ∃ (cs : List (Symbol M)) (after : Decoder w),
      cs.length = (startEvents w (opLabel op)).length ∧ Covers (opaqueEnter Q s op) after ∧
      decode (startEvents w (opLabel op)) cs d = (after, []) := by
  cases op with
  | insert p b =>
    obtain ⟨c, hc⟩ := covers_enter_insert Q s d hd p b
    exact ⟨[c], (decodeStep (.arrive b) c d).1, by simp [startEvents,opLabel], hc,
      by simp [startEvents, opLabel, decode, decodeStep, afterAdd]⟩
  | extractMin =>
    exact ⟨[], d, by simp [startEvents, opLabel], covers_local s d hd _, by simp [startEvents, opLabel, decode]⟩

theorem encode_run {w M : Nat} (Q : OpaqueProgram w M) (fuel : Nat)
    (s : OpaqueState w M) (coins : List (BitVec w)) (h : List (Operation Nat)) (r : OpaqueRun w M)
    (hr : opaqueRun Q fuel s coins h = some r) (d : Decoder w) (hd : Covers s d) :
    ∃ (cs : List (Symbol M)) (after : Decoder w),
      cs.length = (events (h.map opLabel) r.traces).length ∧ Covers r.state after ∧
      decode (events (h.map opLabel) r.traces) cs d = (after, selected (h.map opLabel) r.answers) := by
  induction h generalizing s coins r d with
  | nil =>
    simp only [opaqueRun, Option.some.injEq] at hr
    subst r
    exact ⟨[], d, by simp [events], hd, by simp [events,decode,selected]⟩
  | cons op h ih =>
    cases hc : opaqueCall Q fuel (opaqueEnter Q s op) coins with
    | none => simp [opaqueRun,hc] at hr
    | some call =>
      cases hs : opaqueRun Q fuel call.state call.remainingCoins h with
      | none => simp [opaqueRun,hc,hs] at hr
      | some rest =>
        simp [opaqueRun, hc, hs, Option.pure_def] at hr
        subst r
        obtain ⟨initial, entered, hi, henter, hdi⟩ := encode_enter Q s d hd op
        obtain ⟨working, called, hw, hcalled, hdw⟩ := encode_call Q fuel _ coins call hc entered henter (opLabel op).isNone
        obtain ⟨last, done, hl, hdone, hdl⟩ := ih call.state call.remainingCoins rest hs called hcalled
        have hlen : (initial ++ working).length = (callEvents (opLabel op) call.probes).length := by
          simp [callEvents, hi, hw, Nat.add_assoc]
        refine ⟨(initial ++ working) ++ last, done, ?_, hdone, ?_⟩
        · simp only [List.length_append] at hlen
          simp [events, hl]
          omega
        · have hstep : decode (callEvents (opLabel op) call.probes) (initial ++ working) d =
              (called, if (opLabel op).isNone then (answerLabel call.answer).toList else []) := by
            unfold callEvents
            rw [decode_append _ _ _ _ _ hi]
            simp [hdi, hdw]
          change decode (callEvents (opLabel op) call.probes ++ events (h.map opLabel) rest.traces)
            ((initial ++ working) ++ last) d = _
          rw [decode_append _ _ _ _ _ hlen]
          simp [hstep, hdl, selected]

/-- The public skeleton of an experiment keeps arrivals but drops priorities. -/
def publicSkeleton {n : Nat} (b : Fin n → Nat) : List (Option Nat) :=
  (List.ofFn fun i => some (b i)) ++ List.replicate n none

theorem experiment_skeleton {n : Nat} (b : Fin n → Nat) (X : Fin n → Fin n) :
    (experimentHistory b X).map opLabel = publicSkeleton b := by
  simp [experimentHistory, publicSkeleton, List.map_ofFn, opLabel, Function.comp_def]

theorem publicSkeleton_length {n : Nat} (b : Fin n → Nat) : (publicSkeleton b).length = 2 * n := by
  simp [publicSkeleton]; omega

end DOPriorityQueue.Construction.Supplement.Routing
end RoutingHistoriesPacket

section StableOutputsPacket
namespace DOPriorityQueue.Construction.Supplement.Routing

local instance : Std.Total (@keyLE Nat) := ⟨fun a b => by unfold keyLE; omega⟩
local instance : IsTrans (Record Nat) (@keyLE Nat) := ⟨fun a b c h₁ h₂ => by
  unfold keyLE at h₁ h₂ ⊢
  omega⟩

def load (i : Nat) (q : List (Record Nat)) : List (Nat × Nat) → List (Record Nat)
  | [] => q
  | (p,b) :: rest => load (i+1) (List.orderedInsert keyLE ⟨p,i,b⟩ q) rest

def stamp (i : Nat) : List (Nat × Nat) → List (Record Nat)
  | [] => []
  | (p,b) :: rest => ⟨p,i,b⟩ :: stamp (i+1) rest

theorem load_sorted (i : Nat) (q : List (Record Nat)) (ps : List (Nat × Nat))
    (hq : q.Pairwise keyLE) : (load i q ps).Pairwise keyLE := by
  induction ps generalizing i q with
  | nil => exact hq
  | cons a ps ih =>
    rcases a with ⟨p,b⟩
    exact ih _ _ (hq.orderedInsert _ _)

theorem load_perm (i : Nat) (q : List (Record Nat)) (ps : List (Nat × Nat)) :
    (load i q ps).Perm (q ++ stamp i ps) := by
  induction ps generalizing i q with
  | nil => simp [load,stamp]
  | cons a ps ih =>
    rcases a with ⟨p,b⟩
    let r : Record Nat := ⟨p,i,b⟩
    change (load (i+1) (List.orderedInsert keyLE r q) ps).Perm (q ++ r :: stamp (i+1) ps)
    exact (ih _ _).trans (((List.perm_orderedInsert keyLE r q).append_right _).trans List.perm_middle.symm)

theorem stamp_ofFn {n : Nat} (f : Fin n → Nat × Nat) (start : Nat) :
    stamp start (List.ofFn f) = List.ofFn (fun i => (⟨(f i).1,start+i.val,(f i).2⟩ : Record Nat)) := by
  induction n generalizing start with
  | zero => simp [List.ofFn_zero,stamp]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [stamp]
    rw [ih]
    simp only [Fin.val_zero, Nat.add_zero, List.cons.injEq, true_and]
    congr 1
    funext i
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem queueRun_insertions (i : Nat) (q : List (Record Nat)) (ps : List (Nat × Nat))
    (rest : List (Operation Nat)) :
    queueRun i q (ps.map (fun p => .insert p.1 p.2) ++ rest) =
      List.replicate ps.length Answer.inserted ++ queueRun (i+ps.length) (load i q ps) rest := by
  induction ps generalizing i q with
  | nil => simp [load]
  | cons a ps ih =>
    rcases a with ⟨p,b⟩
    simp only [List.map_cons, List.cons_append, queueRun, queueStep, List.length_cons,
      List.replicate_succ, load]
    rw [ih]
    congr 3
    omega

theorem queueRun_extractions (i : Nat) (q : List (Record Nat)) :
    queueRun i q (List.replicate q.length Operation.extractMin) =
      q.map (fun r => Answer.extracted (some (r.priority,r.payload))) := by
  induction q generalizing i with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons, List.replicate_succ, queueRun, queueStep, List.map_cons]
    rw [ih]

def sourceRecord {n : Nat} (b : Fin n → Nat) (X : Fin n → Fin n) (i : Fin n) : Record Nat :=
  ⟨(X i).val+1,i.val+1,b i⟩

theorem sourceRecord_key {n : Nat} (b : Fin n → Nat) (X : Fin n → Fin n) (i j : Fin n) :
    keyLE (sourceRecord b X i) (sourceRecord b X j) ↔
      (X i).val < (X j).val ∨ ((X i).val = (X j).val ∧ i.val ≤ j.val) := by
  simp [keyLE,sourceRecord]

theorem sorted_source_records {n : Nat} (b : Fin n → Nat) (X : Fin n → Fin n) :
    ((stablePermutation X).map (sourceRecord b X)).Pairwise keyLE := by
  unfold stablePermutation
  apply List.Pairwise.map
  · intro i j h
    exact (sourceRecord_key b X i j).mpr (of_decide_eq_true h)
  · apply List.pairwise_mergeSort
    · intro i j k hij hjk
      simp only [decide_eq_true_eq] at *
      omega
    · intro i j
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

theorem experiment_answers {n : Nat} (b : Fin n → Nat) (X : Fin n → Fin n) :
    exactAnswers (experimentHistory b X) = List.replicate n Answer.inserted ++
      ((stablePermutation X).map fun i => Answer.extracted (some ((X i).val+1,b i))) := by
  let ps := List.ofFn (fun i : Fin n => ((X i).val+1,b i))
  let q := load 1 [] ps
  let desired := (stablePermutation X).map (sourceRecord b X)
  have hst : stamp 1 ps = (List.finRange n).map (sourceRecord b X) := by
    dsimp [ps]
    rw [stamp_ofFn, List.ofFn_eq_map]
    simp [sourceRecord, Nat.add_comm]
  have hp : q.Perm desired := by
    have hp₀ := load_perm 1 [] ps
    rw [List.nil_append,hst] at hp₀
    exact hp₀.trans ((List.mergeSort_perm _ _).map (sourceRecord b X)).symm
  have hqs := load_sorted 1 [] ps (by simp)
  have heq : q = desired := by
    apply List.Perm.eq_of_pairwise _ hqs (sorted_source_records b X) hp
    intro a d ha hd had hda
    have ham := hp.mem_iff.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ham
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
    rw [sourceRecord_key] at had hda
    have hv : i.val = j.val := by omega
    cases Fin.ext hv
    rfl
  have hlen : q.length = n := by
    rw [heq]
    simp only [desired, List.length_map,stablePermutation,List.length_mergeSort,List.length_finRange]
  have hmap : ps.map (fun p => Operation.insert p.1 p.2) =
      List.ofFn (fun i => Operation.insert ((X i).val+1) (b i)) := by
    simp [ps,List.map_ofFn,Function.comp_def]
  rw [exactAnswers, experimentHistory, ← hmap, queueRun_insertions]
  change List.replicate ps.length Answer.inserted ++ queueRun (1+ps.length) q
    (List.replicate n Operation.extractMin) = _
  have hex := queueRun_extractions (1+ps.length) q
  rw [hlen] at hex
  rw [hex,heq]
  simp [ps, desired,List.map_map,sourceRecord,Function.comp_def]

end DOPriorityQueue.Construction.Supplement.Routing
end StableOutputsPacket

section RoutingEntropyPacket
set_option autoImplicit false
open scoped ENNReal BigOperators

namespace DOPriorityQueue.Construction.Supplement
open SpanForestStream.Unrestricted

theorem entropyBits_le_log_card {α : Type} (p : PMF α) (S : Finset α)
    (hs : ∀ a ∈ p.support, a ∈ S) :
    entropyBits p ≤ ENNReal.ofReal (Real.logb 2 S.card) := by
  classical
  have hz {a : α} (ha : a ∉ S) : p a = 0 :=
    by_contra fun hn => ha (hs a ((PMF.mem_support_iff p a).mpr hn))
  have htotal : (∑ a ∈ S, p a) = 1 :=
    (tsum_eq_sum (fun _ h => hz h)).symm.trans p.tsum_coe
  have hreal : (∑ a ∈ S, (p a).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), htotal, ENNReal.toReal_one]
  have hnonempty : S.Nonempty := by
    obtain ⟨a, ha⟩ := p.support_nonempty
    exact ⟨a, hs a ha⟩
  have hk : (0 : ℝ) < S.card := by
    exact_mod_cast hnonempty.card_pos
  have hweights : (∑ _a ∈ S, ((S.card : ℝ)⁻¹)) = 1 := by
    simp [hk.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := S)
    (w := fun _ => (S.card : ℝ)⁻¹) (p := fun a => (p a).toReal)
    (fun _ _ => inv_nonneg.mpr hk.le) hweights (fun a _ => ENNReal.toReal_nonneg (a := p a))
  simp only [smul_eq_mul, ← Finset.mul_sum, hreal, mul_one] at hj
  have hsum : (∑ a ∈ S, Real.negMulLog (p a).toReal) ≤ Real.log S.card := by
    rw [Real.negMulLog, Real.log_inv, neg_mul_neg] at hj
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hk)).mp (by simpa [mul_comm] using hj)
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hterm (a : α) :
      -((p a).toReal * Real.logb 2 (p a).toReal) = Real.negMulLog (p a).toReal / Real.log 2 := by
    unfold Real.logb Real.negMulLog
    ring
  unfold entropyBits
  simp only [hterm]
  rw [tsum_eq_sum (s := S) (fun a ha => by simp [hz ha])]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ =>
    div_nonneg (Real.negMulLog_nonneg ENNReal.toReal_nonneg (by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))) hlog.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.sum_div, Real.logb]
  exact div_le_div_of_nonneg_right hsum hlog.le

private theorem valid_experiment {n T U : Nat} (b : Fin n → Nat) (X : Fin n → Fin n)
    (hT : 2 * n ≤ T) (hU : n ≤ U) :
    validHistory T U (experimentHistory b X) := by
  unfold validHistory experimentHistory
  constructor
  · simp
    omega
  · intro op h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      have := (X i).isLt
      exact ⟨by omega, by omega⟩
    · have he := List.eq_of_mem_replicate h
      subst op
      trivial

private theorem support_opaque_trace {n T U M w : Nat} (Q : OpaqueProgram w M)
    (b : Fin n → Nat) (X : Fin n → Fin n) (v : RAM.Trace w)
    (hT : 2 * n ≤ T) (hU : n ≤ U) (hc : opaqueCorrect Q T U)
    (hv : v ∈ (opaqueKernel Q (experimentHistory b X)).support) :
    ∃ fuel coins r, opaqueRun Q fuel (opaqueInitial Q) coins (experimentHistory b X) = some r ∧
      r.traces = v := by
  classical
  let hist := experimentHistory b X
  have hnorm := (hc hist (valid_experiment b X hT hU)).2.2
  have hm : opaqueKernel Q hist v = opaqueMass Q hist v := by
    simp [opaqueKernel, hnorm]
    rfl
  have hpositive := (PMF.mem_support_iff (opaqueKernel Q hist) v).mp hv
  rw [hm] at hpositive
  unfold opaqueMass at hpositive
  simp only [ne_eq, ENNReal.tsum_eq_zero, not_forall] at hpositive
  obtain ⟨coins, hcoins⟩ := hpositive
  cases ho : opaqueCompleted Q hist coins with
  | none => simp [ho] at hcoins
  | some r =>
    have heq : r.traces = v := by
      by_contra h
      simp [ho, h] at hcoins
    unfold opaqueCompleted at ho
    dsimp only at ho
    split at ho
    next h => exact ⟨Nat.find h, coins, r, ho, heq⟩
    next => contradiction

theorem support_routing {n T U M w : Nat} (Q : OpaqueProgram w M) (b : Fin n → Nat)
    (hT : 2 * n ≤ T) (hU : n ≤ U) (hc : opaqueCorrect Q T U) (v : RAM.Trace w)
    (hpos : ((experimentLaw (opaqueKernel Q) b).map Prod.snd) v ≠ 0) :
    ∀ π ∈ (condLaw (experimentLaw (opaqueKernel Q) b) Prod.snd (fun z => stablePermutation z.1) v).support,
      π ∈ tracePermutations Q b v := by
  classical
  let law := experimentLaw (opaqueKernel Q) b
  obtain ⟨z, hz, hv⟩ := (PMF.mem_support_map_iff (p := law) (f := Prod.snd) (b := v)).mp hpos
  have hex : ∃ z' ∈ {z' | z'.2 = v}, z' ∈ law.support := ⟨z, hv, hz⟩
  intro π hp
  unfold condLaw condOn at hp
  rw [dif_pos hex] at hp
  obtain ⟨⟨X, v'⟩, hs, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  obtain ⟨hv', hXv⟩ := (PMF.mem_support_filter_iff _).mp hs
  change v' = v at hv'
  subst v'
  change stablePermutation X = π at e
  have hk : v ∈ (opaqueKernel Q (experimentHistory b X)).support := by
    change (X, v) ∈ (experimentLaw (opaqueKernel Q) b).support at hXv
    unfold experimentLaw at hXv
    obtain ⟨X', _, hvX⟩ := (PMF.mem_support_bind_iff _ _ _).mp hXv
    obtain ⟨vv, hkv, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hvX
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact hkv
  obtain ⟨fuel, coins, r, hr, ht⟩ := support_opaque_trace Q b X v hT hU hc hk
  unfold tracePermutations
  apply Finset.mem_filter.mpr
  refine ⟨?_, ⟨X, fuel, coins, r, hr, ht, e⟩⟩
  rw [← e, List.mem_toFinset, List.mem_permutations]
  exact List.mergeSort_perm _ _

theorem routing_entropy_of_card {n T U M w : Nat} (Q : OpaqueProgram w M) (b : Fin n → Nat)
    (hT : 2 * n ≤ T) (hU : n ≤ U) (hc : opaqueCorrect Q T U)
    (hcard : ∀ v : RAM.Trace w,
      (tracePermutations Q b v).card ≤ (2 * (M + 2)) ^ (probeCount v + 2 * n)) :
    residualEntropy (opaqueKernel Q) b ≤
      (mixedProbes (opaqueKernel Q) b + (2 * n : Nat)) *
        ENNReal.ofReal (Real.logb 2 (2 * (M + 2 : Nat))) := by
  classical
  let law := experimentLaw (opaqueKernel Q) b
  let mass := law.map Prod.snd
  let base : Nat := 2 * (M + 2)
  let cost : ENNReal := ENNReal.ofReal (Real.logb 2 (2 * (M + 2 : Nat)))
  have hbase : (base : ℝ) = 2 * (M + 2 : Nat) := by
    simp [base, Nat.cast_mul]
  have point (v : RAM.Trace w) :
      mass v * entropyBits (condLaw law Prod.snd (fun z => stablePermutation z.1) v) ≤
        mass v * (((probeCount v : ENNReal) + (2 * n : Nat)) * cost) := by
    by_cases hz : mass v = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_left _ bot_le
    let route := tracePermutations Q b v
    let pv := condLaw law Prod.snd (fun z => stablePermutation z.1) v
    have hs : ∀ π ∈ pv.support, π ∈ route :=
      support_routing Q b hT hU hc v hz
    have hnonempty : route.Nonempty := by
      obtain ⟨p, hp⟩ := pv.support_nonempty
      exact ⟨p, hs p hp⟩
    have hbound : (route.card : ℝ) ≤ (base : ℝ) ^ (probeCount v + 2 * n) := by
      exact_mod_cast hcard v
    calc
      entropyBits pv ≤ ENNReal.ofReal (Real.logb 2 route.card) :=
        entropyBits_le_log_card pv route hs
      _ ≤ ENNReal.ofReal (Real.logb 2 ((base : ℝ) ^ (probeCount v + 2 * n))) :=
        ENNReal.ofReal_le_ofReal
          (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hnonempty.card_pos) hbound)
      _ = _ := by
        rw [Real.logb_pow, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.cast_add]
        rw [hbase]
  unfold residualEntropy
  change (∑' v, mass v * entropyBits (condLaw law Prod.snd (fun z => stablePermutation z.1) v))
    ≤ (mixedProbes (opaqueKernel Q) b + (2 * n : Nat)) * cost
  refine (ENNReal.tsum_le_tsum point).trans_eq ?_
  simp only [← mul_assoc, ENNReal.tsum_mul_right, mul_add, ENNReal.tsum_add, PMF.tsum_coe, one_mul]
  rfl

theorem exactRoutingEntropyClause :
    (
      ∀ (n T U M w : ℕ) (Q : DOPriorityQueue.Construction.Supplement.OpaqueProgram w M) (b : Fin n → ℕ),
        2 ≤ n →
          2 * n ≤ T →
            n ≤ U →
              1 ≤ M →
                Function.Injective b →
                  DOPriorityQueue.Construction.Supplement.opaqueCorrect Q T U →
                    (∀ (v : DOPriorityQueue.Construction.RAM.Trace w),
                        (DOPriorityQueue.Construction.Supplement.tracePermutations Q b v).card ≤
                          (2 * (M + 2)) ^ (DOPriorityQueue.Construction.Supplement.probeCount v + 2 * n)) →
                      DOPriorityQueue.Construction.Supplement.residualEntropy
                          (DOPriorityQueue.Construction.Supplement.opaqueKernel Q) b ≤
                        (DOPriorityQueue.Construction.Supplement.mixedProbes
                              (DOPriorityQueue.Construction.Supplement.opaqueKernel Q) b +
                            ↑(2 * n)) *
                          ENNReal.ofReal (Real.logb 2 (2 * ↑(M + 2)))
    ) := by
  intro n T U M w Q b hn hT hU hM hb hc hcard
  exact routing_entropy_of_card Q b hT hU hc hcard

example : entropyBits (PMF.pure true) = 0 := by
  unfold entropyBits
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  cases b <;> simp [PMF.pure_apply]

end DOPriorityQueue.Construction.Supplement
end RoutingEntropyPacket

section RoutingBoundPacket
namespace DOPriorityQueue.Construction.Supplement.Routing

theorem selected_append (os ts : List (Option Nat)) (as bs : List (Answer Nat))
    (hlen : os.length = as.length) :
    selected (os ++ ts) (as ++ bs) = selected os as ++ selected ts bs := by
  induction os generalizing as with
  | nil => cases as <;> simp_all [selected]
  | cons o os ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      have he : os.length = as.length := by simpa using hlen
      simp [selected, ih as he, List.append_assoc]

theorem selected_arrivals (tokens : List Nat) (as : List (Answer Nat)) :
    selected (tokens.map some) as = [] := by
  induction tokens generalizing as with
  | nil => simp [selected]
  | cons a tokens ih => cases as <;> simp [selected, ih]

theorem selected_extractions (outputs : List (Nat × Nat)) :
    selected (List.replicate outputs.length none) (outputs.map fun v => Answer.extracted (some v)) =
      outputs.map Prod.snd := by
  induction outputs with
  | nil => rfl
  | cons v vs ih =>
    rcases v with ⟨p,b⟩
    simp [List.replicate_succ, selected, answerLabel, ih]

theorem experiment_selected {n : Nat} (b : Fin n → Nat) (X : Fin n → Fin n) :
    selected (publicSkeleton b) (exactAnswers (experimentHistory b X)) = (stablePermutation X).map b := by
  rw [experiment_answers]
  simp only [publicSkeleton]
  have hprefix : (List.ofFn (fun i => some (b i))) = (List.ofFn b).map some := by
    simp [List.map_ofFn,Function.comp_def]
  rw [selected_append _ _ _ _ (by simp), hprefix, selected_arrivals, List.nil_append]
  let output := (stablePermutation X).map fun i => ((X i).val+1,b i)
  have hlen : output.length = n := by
    simp [output, stablePermutation, List.length_mergeSort]
  have he := selected_extractions output
  rw [hlen] at he
  simpa [output, List.map_map, Function.comp_def] using he

theorem experiment_valid {n T U : Nat} (b : Fin n → Nat) (X : Fin n → Fin n)
    (hT : 2*n ≤ T) (hU : n ≤ U) : validHistory T U (experimentHistory b X) := by
  constructor
  · simpa [experimentHistory, Nat.two_mul] using hT
  · intro op hop
    simp only [experimentHistory, List.mem_append, List.mem_ofFn] at hop
    rcases hop with ⟨j,rfl⟩ | hop
    · exact ⟨by omega, (Nat.succ_le_of_lt (X j).isLt).trans hU⟩
    · have he := List.eq_of_mem_replicate hop
      subst op
      trivial

/-- The trace keeps the call boundaries, so its probes and the public sequence
of arrivals and outputs have a fixed interleaving. Each position needs one
symbol from the alphabet of size M + 2. -/
theorem trace_card {n T U M w : Nat} (Q : OpaqueProgram w M) (b : Fin n → Nat)
    (hT : 2*n ≤ T) (hU : n ≤ U) (hb : Function.Injective b) (hc : opaqueCorrect Q T U)
    (v : RAM.Trace w) :
    (tracePermutations Q b v).card ≤ (M+2)^(probeCount v + 2*n) := by
  classical
  let schedule := events (publicSkeleton b) v
  let symbols := Fin schedule.length → Symbol M
  let output : symbols → List Nat := fun c => (decode schedule (List.ofFn c) (seed w)).2
  have himage : (tracePermutations Q b v).image (List.map b) ⊆ Finset.univ.image output := by
    intro l hl
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hl
    rcases (Finset.mem_filter.mp hπ).2 with ⟨X, fuel, coins, r, hrun, htrace, hsort⟩
    obtain ⟨cs, d, hsize, _, hdec⟩ := encode_run Q fuel _ _ _ r hrun (seed w) (covers_initial Q)
    have ha : r.answers = exactAnswers (experimentHistory b X) :=
      (hc _ (experiment_valid b X hT hU)).2.1 fuel coins r hrun
    rw [experiment_skeleton, htrace] at hsize hdec
    rw [ha, experiment_selected, hsort] at hdec
    change cs.length = schedule.length at hsize
    let f : symbols := fun k => cs[k.val]'(by simpa [hsize] using k.isLt)
    have hf : List.ofFn f = cs := by
      apply List.ext_get
      · simp [hsize]
      · intro i hi hj
        simp [f]
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
    simpa [output, hf, schedule] using congrArg Prod.snd hdec
  have hbound : (Finset.univ.image output).card ≤ (M+2)^schedule.length := by
    calc
      _ ≤ (Finset.univ : Finset symbols).card := Finset.card_image_le
      _ = (M+2)^schedule.length := by simp [symbols, Symbol, Fintype.card_fun]
  calc
    (tracePermutations Q b v).card = ((tracePermutations Q b v).image (List.map b)).card :=
      (Finset.card_image_of_injective _ (List.map_injective_iff.mpr hb)).symm
    _ ≤ (Finset.univ.image output).card := Finset.card_le_card himage
    _ ≤ (M+2)^schedule.length := hbound
    _ ≤ (M+2)^(probeCount v + 2*n) := Nat.pow_le_pow_right (by omega) (by
      simpa [schedule, publicSkeleton_length] using events_length (publicSkeleton b) v)

theorem routing_full {n T U M w : Nat} (Q : OpaqueProgram w M) (b : Fin n → Nat)
    (hT : 2*n ≤ T) (hU : n ≤ U) (hb : Function.Injective b) (hc : opaqueCorrect Q T U) :
    (∀ v : RAM.Trace w, (tracePermutations Q b v).card ≤ (2*(M+2))^(probeCount v+2*n)) ∧
    residualEntropy (opaqueKernel Q) b ≤ (mixedProbes (opaqueKernel Q) b + (2*n : Nat)) *
      ENNReal.ofReal (Real.logb 2 (2*(M+2 : Nat))) := by
  have hcard (v : RAM.Trace w) := (trace_card Q b hT hU hb hc v).trans
    (Nat.pow_le_pow_left (by omega : M+2 ≤ 2*(M+2)) _)
  exact ⟨hcard, routing_entropy_of_card Q b hT hU hc hcard⟩

end DOPriorityQueue.Construction.Supplement.Routing
end RoutingBoundPacket

section RoutingTarget
open DOPriorityQueue.Construction DOPriorityQueue.Construction.Supplement
open DOPriorityQueue.Construction.Supplement.Routing

theorem solution (n T U M w : ℕ) (Q : OpaqueProgram w M) (b : Fin n → ℕ)
    (_hn : 2 ≤ n) (hT : 2 * n ≤ T) (hU : n ≤ U) (_hM : 1 ≤ M)
    (hb : Function.Injective b) (hcorrect : opaqueCorrect Q T U) :
    (∀ v : RAM.Trace w,
      (tracePermutations Q b v).card ≤ (2 * (M + 2)) ^ (probeCount v + 2 * n)) ∧
    residualEntropy (opaqueKernel Q) b ≤
      (mixedProbes (opaqueKernel Q) b + (2 * n : ℕ)) *
        ENNReal.ofReal (Real.logb 2 (2 * (M + 2 : ℕ))) :=
  routing_full Q b hT hU hb hcorrect

end RoutingTarget
