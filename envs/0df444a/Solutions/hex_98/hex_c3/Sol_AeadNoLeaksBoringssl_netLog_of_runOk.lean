-- Prove2me | solution 1 for AeadNoLeaksBoringssl.netLog_of_runOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T11:13:27.345219+00:00
-- url     : https://prove2.me/submissions/55cc3a7e-7afc-404d-9fde-c1d1e8092d86

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

namespace AeadNoLeaksBoringssl.RunOkProof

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

theorem step_aux (L0 : List AllocEv) (B0 : Blocks) :
    ∀ (cs : List Call) (o : TlBlocks) (C C' : Blocks),
      NetLog B0 L0 (o.blocks ++ C) → RunOk o C cs C' →
      NetLog B0 (L0 ++ cs.flatMap Call.evs) C' := by
  intro cs
  induction cs generalizing L0 with
  | nil =>
    intro o C C' hN hR
    obtain ⟨rfl, rfl⟩ := hR
    simpa [TlBlocks.blocks] using hN
  | cons c cs ih =>
    intro o C C' hN hR
    obtain ⟨hco, hok, rest, hperm, hmal, hrun⟩ := hR
    obtain ⟨hnd0, hnd1, hrep⟩ := hN
    obtain ⟨hcn0, hcn1, hcrep⟩ := hok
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
    have hfr := frame rest.sizeAt hcrep hcompat
      (fun p n hm => hmal p n hm)
    obtain ⟨hfr1, hfr2⟩ := hfr
    -- the new C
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
    have hrep2 : Replays (B0.sizeAt) (L0 ++ c.evs) (c.o'.blocks ++ (rest ++ c.gained)).sizeAt := by
      rw [← e2, sizeAt_append]
      refine replays_append hrep ?_
      rw [e1, sizeAt_append]; exact hfr1
    have := ih (L0 ++ c.evs) c.o' (rest ++ c.gained) C' ⟨hnd0, nd5, hrep2⟩ hrun
    simpa [List.append_assoc] using this

end AeadNoLeaksBoringssl.RunOkProof

theorem netLog_of_runOk_dev : ∀ (cs : List AeadNoLeaksBoringssl.Call) (C' : Libc.AllocLog.Blocks),
    AeadNoLeaksBoringssl.RunOk .none [] cs C' → Libc.AllocLog.NetLog [] (cs.flatMap AeadNoLeaksBoringssl.Call.evs) C' := by
  intro cs C' h
  have := AeadNoLeaksBoringssl.RunOkProof.step_aux [] [] cs .none [] C'
    (by simp [AeadNoLeaksBoringssl.TlBlocks.blocks, Libc.AllocLog.NetLog, Libc.AllocLog.Replays]) h
  simpa using this


theorem solution :
    ∀ (cs : List AeadNoLeaksBoringssl.Call) (C' : Libc.AllocLog.Blocks),
      AeadNoLeaksBoringssl.RunOk .none [] cs C' → Libc.AllocLog.NetLog [] (cs.flatMap AeadNoLeaksBoringssl.Call.evs) C' :=
  netLog_of_runOk_dev
