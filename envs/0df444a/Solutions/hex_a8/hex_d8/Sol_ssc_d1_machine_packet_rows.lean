-- Prove2me | solution 1 for ssc_d1_machine_packet_rows
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:10.443474+00:00
-- url     : https://prove2.me/submissions/c7bc9411-3046-478b-93ef-0c268c831ad2

import Definitions.hex_5f.hex_03.Def_SscPacketSweep
import Theorems.hex_0e.hex_dd.Thm_ssc_d1_machine_packet_term

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Block Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram
open Ssc.D1.PacketTerm

private theorem once {v} (i : Fin v) (b : Block v) (h : i∉b.writes) (s : Store v) (bit : Bool) (tail : List Bool)
    (eq : s i=bit::tail) : (times i b h).proc.result s=(times i b h).proc.result (b.proc.result (Function.update s i tail)) :=
  (Proc.repeat_step i b.proc (b.frame i h) s bit tail eq).1

attribute [local irreducible] PacketTerm.program

/-- The counted sweep consumes one choice field for every row, updating the packed target
and scalar product in place. The row and digit buffers may each have an unread suffix. -/
theorem solution {v w m : ℕ} {A R : Type} [CommRing R] (K : Kernel v)
    (params : Store v) (ops : RingCode A) (codec : TapeCodec A) (one : A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w)
    (read : A→R) (alg : ops.Correct read) (inj : Function.Injective read)
    (bits rest suffix : List Bool) (pairs : List (PacketRow A m × List Bool)) (width : ℕ)
    (uniform : ∀ x∈pairs,x.2.length=width) (xs : List ℕ) (acc : A) (s : Store ((v+32)+24))
    (frame : Frame (w:=w) (m:=m) K params ops codec one bits s)
    (input : s (pub v 0)=PacketSweep.source codec pairs++rest)
    (raw : s (aux v 0)=PacketSweep.counters pairs++suffix) (dw : (s (aux v 1)).length=width)
    (cap : (s (aux v 4)).length=m+1) (target : s (aux v 2)=TargetDebit.encoding xs)
    (size : xs.length=m) (current : s (aux v 3)=codec.write acc) (count : (s (aux v 17)).length=pairs.length) :
    let z := PacketSweep.value ops one bits (xs,acc) pairs
    let t := (PacketSweep.loop K).proc.result s
    Frame (w:=w) (m:=m) K params ops codec one bits t ∧ t (pub v 0)=rest ∧ t (aux v 0)=suffix ∧
    t (aux v 2)=TargetDebit.encoding z.1 ∧ t (aux v 3)=codec.write z.2 := by
  have safe : aux v 17∉(PacketTerm.program K).writes := protectedAux K 17 (by decide) (by decide)
  induction pairs generalizing xs acc s with
  | nil =>
    have none := (Proc.repeat_empty _ _ ((PacketTerm.program K).frame _ safe) s (List.length_eq_zero_iff.mp count)).1
    change (PacketSweep.loop K).proc.result s=s at none
    dsimp only; rw [none]
    exact ⟨frame,by simpa [PacketSweep.source] using input,by simpa [PacketSweep.counters] using raw,target,current⟩
  | cons x pairs ih =>
    obtain ⟨b,bs,eq⟩ := List.exists_cons_of_ne_nil (l:=s (aux v 17)) (by intro h; simp [h] at count)
    let a := Function.update s (aux v 17) bs
    let t := (PacketTerm.program K).proc.result a
    let z := PacketTerm.update ops one bits (xs,acc) x
    have rep : (PacketSweep.loop K).proc.result s=(PacketSweep.loop K).proc.result t := once _ _ safe s b bs eq
    have src : a (pub v 0)=(TapeCodec.row codec m).write x.1++(PacketSweep.source codec pairs++rest) := by
      simpa only [a,Function.update_of_ne (pubAux 0 17),PacketSweep.source,List.flatMap_cons,List.append_assoc] using input
    have before (j : Fin 24) (ne : j≠17) : a (aux v j)=s (aux v j) := Function.update_of_ne ((aux v).injective.ne ne) ..
    have from_ : a (aux v 0)=x.2++(PacketSweep.counters pairs++suffix) := by
      rw [before 0 (by decide),raw]; simp [PacketSweep.counters,List.append_assoc]
    have length : (a (aux v 1)).length=x.2.length := by rw [before 1 (by decide),dw,uniform x (by simp)]
    have lim : (a (aux v 4)).length=m+1 := (congrArg List.length (before 4 (by decide))).trans cap
    have term := ssc_d1_machine_packet_term K params ops codec one valid fixed read alg inj bits
      (PacketSweep.source codec pairs++rest) x.2 (PacketSweep.counters pairs++suffix) x.1 xs acc a
      (PacketSweep.dropGuard K params ops codec one bits s bs frame) src from_ length lim
      ((before 2 (by decide)).trans target) size ((before 3 (by decide)).trans current)
    obtain ⟨f,rows,digits,paid,prod⟩ := term
    have preserved (j : Fin 24) (h : j∉PacketDigit.program.writes) (ne : j≠3) : t (aux v j)=a (aux v j) :=
      (PacketTerm.program K).frame _ (protectedAux K j h ne) a
    have wt : (t (aux v 1)).length=width := (congrArg List.length ((preserved 1 (by decide) (by decide)).trans (before 1 (by decide)))).trans dw
    have mx : (t (aux v 4)).length=m+1 := (congrArg List.length (preserved 4 (by decide) (by decide))).trans lim
    have left : t (aux v 17)=bs := (preserved 17 (by decide) (by decide)).trans (Function.update_self (aux v 17) bs s)
    have cnt : (t (aux v 17)).length=pairs.length := by rw [left]; simpa [eq] using count
    have sz : z.1.length=m := (updateLength ops one bits (xs,acc) x).trans size
    have continuation := ih (fun y hy=>uniform y (by simp [hy])) z.1 z.2 t f rows digits wt mx paid sz prod cnt
    rw [rep]; exact continuation
