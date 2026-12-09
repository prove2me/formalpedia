-- Prove2me | solution 1 for AeadNoLeaksBoringssl.netLog_of_stepsOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T11:47:55.092541+00:00
-- url     : https://prove2.me/submissions/d65fe817-81b6-428f-b34f-0d580b2cbdb1

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

namespace AeadNoLeaksBoringssl.StepsOkProof

open Libc.AllocLog

/-- Merge two live-maps, the first taking precedence. -/
def merge (f R : BitVec 64 → Option Nat) (q : BitVec 64) : Option Nat :=
  match f q with
  | some n => some n
  | none => R q

theorem sizeAt_append (A R : Blocks) : (A ++ R).sizeAt = merge A.sizeAt R.sizeAt := by
  funext q
  simp only [Blocks.sizeAt, merge, List.find?_append]
  cases h : A.find? (fun b => b.1 = q) <;> simp

theorem sizeAt_ne_none_iff (l : Blocks) (q : BitVec 64) :
    l.sizeAt q ≠ none ↔ q ∈ l.map Prod.fst := by
  unfold Blocks.sizeAt
  constructor
  · intro h
    cases hf : l.find? (fun b => b.1 = q) with
    | none => simp [hf] at h
    | some b =>
      have := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      simp at this
      exact List.mem_map.2 ⟨b, hm, this⟩
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    have : (l.find? (fun x => x.1 = b.1)).isSome := by
      rw [List.find?_isSome]; exact ⟨b, hb, by simp⟩
    cases hf : l.find? (fun x => x.1 = b.1) with
    | none => simp [hf] at this
    | some _ => simp

theorem sizeAt_eq_some_iff (l : Blocks) (nd : (l.map Prod.fst).Nodup) (q : BitVec 64) (n : Nat) :
    l.sizeAt q = some n ↔ (q, n) ∈ l := by
  induction l with
  | nil => simp [Blocks.sizeAt]
  | cons b t ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases hb : b.1 = q
    · have h1 : Blocks.sizeAt (b :: t) q = some b.2 := by simp [Blocks.sizeAt, hb]
      rw [h1]
      constructor
      · intro h
        have : b.2 = n := Option.some.inj h
        subst this; subst hb; simp
      · intro h
        rcases List.mem_cons.1 h with h | h
        · rw [← h]
        · exact absurd (hb ▸ List.mem_map.2 ⟨_, h, rfl⟩) nd.1
    · have h1 : Blocks.sizeAt (b :: t) q = Blocks.sizeAt t q := by simp [Blocks.sizeAt, hb]
      rw [h1, ih nd.2]
      constructor
      · intro h; exact List.mem_cons_of_mem _ h
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact absurd (by rw [← h]) hb
        · exact h

theorem sizeAt_perm {l1 l2 : Blocks} (hp : l1.Perm l2) (nd : (l1.map Prod.fst).Nodup) :
    l1.sizeAt = l2.sizeAt := by
  have nd2 : (l2.map Prod.fst).Nodup := (hp.map _).nodup_iff.1 nd
  funext q
  cases h1 : l1.sizeAt q with
  | none =>
    cases h2 : l2.sizeAt q with
    | none => rfl
    | some n =>
      exfalso
      have := (sizeAt_eq_some_iff l2 nd2 q n).1 h2
      have h3 := (sizeAt_eq_some_iff l1 nd q n).2 (hp.symm.subset this)
      rw [h1] at h3; cases h3
  | some n =>
    have := (sizeAt_eq_some_iff l1 nd q n).1 h1
    exact ((sizeAt_eq_some_iff l2 nd2 q n).2 (hp.subset this)).symm

theorem replays_append {f g h : BitVec 64 → Option Nat} {L1 L2 : List AllocEv} :
    Replays f L1 g → Replays g L2 h → Replays f (L1 ++ L2) h := by
  induction L1 generalizing f with
  | nil => intro h1 h2; simp only [Replays] at h1; subst h1; simpa using h2
  | cons e t ih =>
    intro h1 h2
    cases e with
    | malloc p n => exact ⟨h1.1, ih h1.2 h2⟩
    | free p bs => exact ⟨h1.1, ih h1.2 h2⟩

theorem frame {L : List AllocEv} {f g : BitVec 64 → Option Nat} (R : BitVec 64 → Option Nat)
    (hr : Replays f L g) :
    ∀ (_ : ∀ q, f q ≠ none → R q = none)
      (_ : ∀ p n, AllocEv.malloc p n ∈ L → R p = none),
      Replays (merge f R) L (merge g R) ∧ ∀ q, g q ≠ none → R q = none := by
  induction L generalizing f with
  | nil =>
    simp only [Replays] at hr; subst hr
    intro h1 _; exact ⟨rfl, h1⟩
  | cons e t ih =>
    intro h1 h2
    cases e with
    | malloc p n =>
      obtain ⟨hp, hrest⟩ := hr
      have hRp : R p = none := h2 p n (by simp)
      have := ih (f := fun q => if q = p then some n else f q) hrest
        (by
          intro q hq
          by_cases h : q = p
          · subst h; exact hRp
          · simp only [h, if_false] at hq; exact h1 q hq)
        (fun p' n' hm => h2 p' n' (List.mem_cons_of_mem _ hm))
      refine ⟨⟨by simp [merge, hp, hRp], ?_⟩, this.2⟩
      have e : (fun q => if q = p then some n else merge f R q) =
          merge (fun q => if q = p then some n else f q) R := by
        funext q; by_cases h : q = p <;> simp [merge, h]
      rw [e]; exact this.1
    | free p bs =>
      obtain ⟨hp, hrest⟩ := hr
      have := ih (f := fun q => if q = p then none else f q) hrest
        (by
          intro q hq
          by_cases h : q = p
          · subst h; simp at hq
          · simp only [h, if_false] at hq; exact h1 q hq)
        (fun p' n' hm => h2 p' n' (List.mem_cons_of_mem _ hm))
      refine ⟨⟨by simp [merge, hp], ?_⟩, this.2⟩
      have hRp : R p = none := h1 p (by rw [hp]; simp)
      have e : (fun q => if q = p then none else merge f R q) =
          merge (fun q => if q = p then none else f q) R := by
        funext q; by_cases h : q = p
        · subst h; simp [merge, hRp]
        · simp [merge, h]
      rw [e]; exact this.1


/-! ## Trace round trip -/

theorem le64_length (v : BitVec 64) : (le64 v).length = 8 := by simp [le64]

theorem ofLe64_le64 (v : BitVec 64) : ofLe64 (le64 v) = v := by
  have hr : List.range 8 = [0,1,2,3,4,5,6,7] := by simp [List.range, List.range.loop]
  unfold ofLe64 le64
  rw [hr]
  simp only [List.map_cons, List.map_nil]
  rw [List.take_of_length_le (by simp)]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons]
  rw [List.foldl_nil]
  have := v.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem ofLe64_append (v : BitVec 64) (r : List (BitVec 8)) : ofLe64 (le64 v ++ r) = v := by
  unfold ofLe64
  rw [List.take_append_of_le_length (by simp [le64_length])]
  have := ofLe64_le64 v
  unfold ofLe64 at this
  rw [List.take_of_length_le (by simp [le64_length])] at this ⊢
  exact this

theorem ofTrace_toTrace (e : AllocEv) (h : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64) :
    AllocEv.ofTrace e.toTrace = some e := by
  cases e with
  | malloc p n =>
    have hn := h p n rfl
    simp only [AllocEv.toTrace, AllocEv.ofTrace]
    have hl : (le64 p ++ le64 (BitVec.ofNat 64 n)).length = 16 := by simp [le64_length]
    rw [if_pos ⟨trivial, hl⟩, ofLe64_append]
    have : (le64 p ++ le64 (BitVec.ofNat 64 n)).drop 8 = le64 (BitVec.ofNat 64 n) := by
      rw [List.drop_append_of_le_length (by simp [le64_length])] <;> simp [le64_length]
    rw [this, ofLe64_le64]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  | free p bs =>
    simp only [AllocEv.toTrace, AllocEv.ofTrace]
    have hne : ¬ (freeTag = mallocTag ∧ (le64 p ++ bs).length = 16) := by
      intro h; exact absurd h.1 (by decide)
    rw [if_neg hne, if_pos ⟨trivial, by simp [le64_length]⟩, ofLe64_append]
    simp [le64_length]

theorem allocLog_append (tr : List Arm64.TraceEvent) (E : List AllocEv)
    (h : ∀ p n, AllocEv.malloc p n ∈ E → n < 2 ^ 64) :
    allocLog (tr ++ E.map AllocEv.toTrace) = allocLog tr ++ E := by
  unfold allocLog
  rw [List.filterMap_append]
  congr 1
  induction E with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons, List.filterMap_cons_some (ofTrace_toTrace e (fun p n he => h p n (he ▸ List.mem_cons_self))),
      ih (fun p n hm => h p n (List.mem_cons_of_mem _ hm))]

/-! ## Freshness gives disjointness from the caller's blocks -/

def liveFrom (h : BitVec 64 → Option Nat) (E : List AllocEv) : BitVec 64 → Option Nat :=
  E.foldl (fun live e => match e with
    | .malloc p n => fun q => if q = p then some n else live q
    | .free p _ => fun q => if q = p then none else live q) h

theorem liveAfter_append (A B : List AllocEv) : liveAfter (A ++ B) = liveFrom (liveAfter A) B := by
  simp only [liveAfter, liveFrom, List.foldl_append]
  rfl

theorem liveFrom_mono (E : List AllocEv) :
    ∀ (f g h : BitVec 64 → Option Nat), Replays f E g → (∀ q, f q ≠ none → h q ≠ none) →
      ∀ q, g q ≠ none → liveFrom h E q ≠ none := by
  induction E with
  | nil =>
    intro f g h hr h1 q hq
    simp only [Replays] at hr; subst hr; exact h1 q hq
  | cons e t ih =>
    intro f g h hr h1 q hq
    cases e with
    | malloc p n =>
      refine ih _ g _ hr.2 ?_ q hq
      intro q' hq'
      by_cases hqp : q' = p
      · simp [hqp]
      · simp only [hqp, if_false] at hq' ⊢; exact h1 q' hq'
    | free p bs =>
      refine ih _ g _ hr.2 ?_ q hq
      intro q' hq'
      by_cases hqp : q' = p
      · simp [hqp] at hq'
      · simp only [hqp, if_false] at hq' ⊢; exact h1 q' hq'

theorem fresh_aux (R : BitVec 64 → Option Nat) :
    ∀ (E : List AllocEv) (f g h : BitVec 64 → Option Nat), Replays f E g →
      (∀ q, R q ≠ none → h q ≠ none) → (∀ q, R q ≠ none → f q = none) →
      (∀ i p n, E[i]? = some (.malloc p n) → liveFrom h (E.take i) p = none) →
      ∀ p n, AllocEv.malloc p n ∈ E → R p = none := by
  intro E
  induction E with
  | nil => intro f g h _ _ _ _ p n hm; simp at hm
  | cons e t ih =>
    intro f g h hr h1 h2 h3 p n hm
    cases e with
    | malloc p0 n0 =>
      have h0 := h3 0 p0 n0 rfl
      have hR0 : R p0 = none := by
        refine Classical.byContradiction fun hne => ?_
        exact h1 p0 hne (by simpa [liveFrom] using h0)
      rcases List.mem_cons.1 hm with he | hm'
      · injection he with e1 e2; subst e1; exact hR0
      · refine ih (fun q => if q = p0 then some n0 else f q) g
          (fun q => if q = p0 then some n0 else h q) hr.2 ?_ ?_ ?_ p n hm'
        · intro q hq
          by_cases hqp : q = p0
          · subst hqp; exact absurd hR0 hq
          · simp only [hqp, if_false]; exact h1 q hq
        · intro q hq
          by_cases hqp : q = p0
          · subst hqp; exact absurd hR0 hq
          · simp only [hqp, if_false]; exact h2 q hq
        · intro i p' n' hi
          exact h3 (i+1) p' n' hi
    | free p0 bs =>
      have hfp : f p0 = some bs.length := hr.1
      have hR0 : R p0 = none := by
        refine Classical.byContradiction fun hne => ?_
        rw [h2 p0 hne] at hfp; cases hfp
      rcases List.mem_cons.1 hm with he | hm'
      · cases he
      · refine ih (fun q => if q = p0 then none else f q) g
          (fun q => if q = p0 then none else h q) hr.2 ?_ ?_ ?_ p n hm'
        · intro q hq
          by_cases hqp : q = p0
          · subst hqp; exact absurd hR0 hq
          · simp only [hqp, if_false]; exact h1 q hq
        · intro q hq
          by_cases hqp : q = p0
          · subst hqp; exact absurd hR0 hq
          · simp only [hqp, if_false]; exact h2 q hq
        · intro i p' n' hi
          exact h3 (i+1) p' n' hi


theorem steps_aux (L0 : List AllocEv) :
    ∀ (cs : List Step) (o : TlBlocks) (C : Blocks) (Ln : List AllocEv),
      NetLog [] Ln (o.blocks ++ C) →
      ∀ (of : TlBlocks) (C' : Blocks) (Lf : List AllocEv),
      StepsOk o C (L0 ++ Ln) cs of C' Lf →
      ∃ L, Lf = L0 ++ L ∧ NetLog [] L (of.blocks ++ C') := by
  intro cs
  induction cs with
  | nil =>
    intro o C Ln hN of C' Lf hS
    obtain ⟨rfl, rfl, rfl⟩ := hS
    exact ⟨Ln, rfl, hN⟩
  | cons c cs ih =>
    intro o C Ln hN of C' Lf hS
    obtain ⟨hco, hlog, hok, rest, hperm, hrun⟩ := hS
    obtain ⟨hnd0, hnd1, hrep⟩ := hN
    obtain ⟨E, htr, hlt, hfresh, hcn0, hcn1, hcrep⟩ := hok
    subst hco
    have hperm1 : (c.o.blocks ++ (c.lost ++ rest)).Perm (c.o.blocks ++ C) :=
      List.Perm.append_left _ hperm
    have nd2 : ((c.o.blocks ++ (c.lost ++ rest)).map Prod.fst).Nodup :=
      (hperm1.map _).nodup_iff.2 hnd1
    have nd3 : (((c.o.blocks ++ c.lost) ++ rest).map Prod.fst).Nodup := by
      rw [List.append_assoc]; exact nd2
    have nd3' := nd3
    rw [List.map_append, List.nodup_append] at nd3'
    have hcompat : ∀ q, (c.o.blocks ++ c.lost).sizeAt q ≠ none → rest.sizeAt q = none := by
      intro q hq
      refine Classical.byContradiction fun hne => ?_
      have h1 := (sizeAt_ne_none_iff _ q).1 hq
      have h2 := (sizeAt_ne_none_iff _ q).1 hne
      exact nd3'.2.2 q (by simpa using h1) q h2 rfl
    -- freshness gives the frame condition
    have hmal : ∀ p n, AllocEv.malloc p n ∈ E → rest.sizeAt p = none := by
      refine fresh_aux rest.sizeAt E _ _ (liveAfter (L0 ++ Ln)) hcrep ?_ ?_ ?_
      · intro q hq
        have hm := (sizeAt_ne_none_iff rest q).1 hq
        have hmC : q ∈ C.map Prod.fst := by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
          exact List.mem_map.2 ⟨b, hperm.subset (List.mem_append_right _ hb), rfl⟩
        have hG : (c.o.blocks ++ C).sizeAt q ≠ none :=
          (sizeAt_ne_none_iff _ q).2 (by simp only [List.map_append, List.mem_append]; exact Or.inr hmC)
        rw [liveAfter_append]
        exact liveFrom_mono Ln _ _ _ hrep (fun q hq => by simp [Blocks.sizeAt] at hq) q hG
      · intro q hq
        refine Classical.byContradiction fun hne => ?_
        exact hq (hcompat q hne)
      · intro i p n hi
        have := hfresh i p n hi
        rw [hlog, liveAfter_append] at this
        exact this
    obtain ⟨hfr1, hfr2⟩ := frame rest.sizeAt hcrep hcompat (fun p n hm => hmal p n hm)
    have hperm2 : ((c.o'.blocks ++ c.gained) ++ rest).Perm (c.o'.blocks ++ (rest ++ c.gained)) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have nd4 : (((c.o'.blocks ++ c.gained) ++ rest).map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hcn1, nd3'.2.1, ?_⟩
      intro a ha b hb hab
      subst hab
      have h1 := (sizeAt_ne_none_iff (c.o'.blocks ++ c.gained) a).2 (by simpa using ha)
      have h2 := hfr2 a h1
      have h3 := (sizeAt_ne_none_iff rest a).2 hb
      exact h3 h2
    have nd5 : ((c.o'.blocks ++ (rest ++ c.gained)).map Prod.fst).Nodup :=
      (hperm2.map _).nodup_iff.1 nd4
    have e1 : (c.o.blocks ++ C).sizeAt = ((c.o.blocks ++ c.lost) ++ rest).sizeAt := by
      rw [List.append_assoc]
      exact (sizeAt_perm hperm1 nd2).symm
    have e2 : ((c.o'.blocks ++ c.gained) ++ rest).sizeAt = (c.o'.blocks ++ (rest ++ c.gained)).sizeAt :=
      sizeAt_perm hperm2 nd4
    have hrep2 : Replays (Blocks.sizeAt []) (Ln ++ E) (c.o'.blocks ++ (rest ++ c.gained)).sizeAt := by
      rw [← e2, sizeAt_append]
      refine replays_append hrep ?_
      rw [e1, sizeAt_append]; exact hfr1
    have hlog' : allocLog c.sf.trace = L0 ++ (Ln ++ E) := by
      rw [htr, allocLog_append _ _ hlt, hlog, List.append_assoc]
    rw [hlog'] at hrun
    exact ih c.o' (rest ++ c.gained) (Ln ++ E) ⟨hnd0, nd5, hrep2⟩ of C' Lf hrun

end AeadNoLeaksBoringssl.StepsOkProof

theorem netLog_of_stepsOk_dev : ∀ (L0 : List Libc.AllocLog.AllocEv) (cs : List AeadNoLeaksBoringssl.Step)
    (of : AeadNoLeaksBoringssl.TlBlocks) (C' : Libc.AllocLog.Blocks) (Lf : List Libc.AllocLog.AllocEv),
    AeadNoLeaksBoringssl.StepsOk .none [] L0 cs of C' Lf →
      ∃ L, Lf = L0 ++ L ∧ Libc.AllocLog.NetLog [] L (of.blocks ++ C') := by
  intro L0 cs of C' Lf h
  exact AeadNoLeaksBoringssl.StepsOkProof.steps_aux L0 cs .none [] []
    (by simp [AeadNoLeaksBoringssl.TlBlocks.blocks, Libc.AllocLog.NetLog, Libc.AllocLog.Replays])
    of C' Lf (by simpa using h)


theorem solution :
    ∀ (L0 : List Libc.AllocLog.AllocEv) (cs : List AeadNoLeaksBoringssl.Step) (of : AeadNoLeaksBoringssl.TlBlocks)
      (C' : Libc.AllocLog.Blocks) (Lf : List Libc.AllocLog.AllocEv),
      AeadNoLeaksBoringssl.StepsOk .none [] L0 cs of C' Lf →
        ∃ L, Lf = L0 ++ L ∧ Libc.AllocLog.NetLog [] L (of.blocks ++ C') :=
  netLog_of_stepsOk_dev
