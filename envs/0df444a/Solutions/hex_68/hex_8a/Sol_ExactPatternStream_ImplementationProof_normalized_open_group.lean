-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.normalized_open_group
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:49:27.985394+00:00
-- url     : https://prove2.me/submissions/d4947dae-7763-49e5-ace2-6d9f168d8f0a

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Tactic
import Theorems.hex_98.hex_d8.Thm_ExactPatternStream_ImplementationProof_open_long_entry

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_succ_first (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = run Q ω (step Q ω c) t := Function.iterate_succ_apply _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.refl {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    Reach Q ω c c := ⟨0,rfl⟩

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

end ExactPatternStream.MachineProof
end

/- Stage.CounterStackImage -/
section
namespace ExactPatternStream.CounterProof
open PackedRAM

theorem slot_read_exact {w : ℕ} {mem : ℕ→BitVec w} {base off width digit : ℕ}
    (xs : List ℕ) (image : SlotsAt mem base off width (digit::xs))
    (fit : digit < 2^width) (result : BitVec w)
    (bits : ∀ j,result.getLsbD j=if j < width then readBit mem base (off+j) else false) :
    result=BitVec.ofNat w digit := by
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  rw [bits,BitVec.getLsbD_ofNat]
  by_cases bound : j < width
  · simp [bound,h,image.1 j bound]
  · have above := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega : width ≤ j)))
    simp [bound,above]

theorem slot_signed_bound {w width digit : ℕ} (fit : digit < 2^width) (widthFit : width+1 ≤ w) :
    2*digit < 2^w := by
  have rise := Nat.mul_lt_mul_of_pos_left fit (by decide : 0 < 2)
  have times : 2*2^width=2^(width+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [times] at rise
  exact Nat.lt_of_lt_of_le rise (Nat.pow_le_pow_right (by decide) widthFit)

end ExactPatternStream.CounterProof
end

/- Stage.PackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem step_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.written ⊆ (step Q ω c).written := by
  cases h : Q[c.pc]? with
  | none => simp [step,h]
  | some I =>
    cases I <;> simp only [step,h,Config.assign]
    all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.refl _ | split <;> simp [Config.assign]

theorem run_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    {s t : ℕ} (h : s≤ t) : (run Q ω c s).written ⊆ (run Q ω c t).written := by
  induction t with
  | zero => have := Nat.eq_zero_of_le_zero h; subst s; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hh
    · exact Finset.Subset.refl _
    · rw [run_succ]; exact (ih (by omega)).trans (step_written_mono Q ω _)

end ExactPatternStream.PackedRAM
end

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_block {P Q : Program} {base w : ℕ} (ω : ℕ → BitVec w)
    (body : ∀ i< Q.length, P[base+i]?=Q[i]?) (fall : ∀ I∈Q,FallThrough I)
    (c : Config w) (pc : c.pc=0) (t : ℕ) (ht : t≤ Q.length) :
    run P ω (atBase base c) t = atBase base (run Q ω c t) ∧
      (run Q ω c t).pc=t := by
  induction t with
  | zero => exact ⟨rfl,pc⟩
  | succ t ih =>
    obtain ⟨rec,ctr⟩ := ih (by omega)
    rw [run_succ,run_succ,rec]
    generalize hc : run Q ω c t=d at ctr ⊢
    have hi : t< Q.length := by omega
    have hinst : Q[t]?=some Q[t] := List.getElem?_eq_getElem hi
    have hP := (body t hi).trans hinst
    have hQ := fall Q[t] (List.getElem_mem hi)
    cases he : Q[t] with
    | halt | jmp _ | bltz _ _ | read _ => simp [he,FallThrough] at hQ
    | _ => simp [step,atBase,ctr,hP,hinst,he,Config.assign,Nat.add_assoc]

end ExactPatternStream.MachineProof
end

/- Stage.CounterRecordSlotFields -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks PackedRAM ImplementationProof

theorem counter_fields_length (width : ℕ) (ds : List ℕ) :
    (counterFields width ds).length = ds.length * width := by
  induction ds with
  | nil => simp [counterFields]
  | cons d ds ih =>
    change (counterField width d ++ counterFields width ds).length = _
    simp [ih,counterField,Nat.succ_mul,Nat.add_comm]

theorem header_image_append_iff {w base off : ℕ} (c : Config w) (x y : List Bool) :
    HeaderImage c base off (x++y) ↔
      HeaderImage c base off x ∧ HeaderImage c base (off+x.length) y := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,fun j hj => ?_⟩
    · rw [h j (by simp only [List.length_append]; omega),List.getElem?_append_left hj]
    · rw [Nat.add_assoc,h _ (by simp only [List.length_append]; omega),
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  · rintro ⟨hx,hy⟩ j hj
    by_cases h : j < x.length
    · rw [List.getElem?_append_left h,hx _ h]
    · have q := Nat.le_of_not_gt h
      rw [List.getElem?_append_right q]
      have atBit := hy (j-x.length) (by simp only [List.length_append] at hj; omega)
      rwa [show off+x.length+(j-x.length)=off+j by omega] at atBit

theorem counter_record_prefix_length (h u c : ℕ) (seed hash : Fin h → Bool)
    (x y : Fin u → Bool) (tr : Fin (c+2) × Bool) (r q : Fin (c+2)) :
    (counterRecordPrefix h u c seed hash x y tr r q).length =
      2*h + 2*u + Nat.clog 2 (2*(c+2)) + 2*Nat.clog 2 (c+2) := by
  simp only [counterRecordPrefix,List.length_append,counterField,List.length_ofFn]
  omega

end ExactPatternStream.CounterProof
end

/- Stage.RegisterCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reg_circuit {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (s : List Assignment) (c : Config w)
    (code : ∀ i< s.length,Q[c.pc+i]?=(s[i]?.map Assignment.instr)) :
    let d:=run Q ω c s.length
    d.pc=c.pc+s.length ∧ d.mem=regEval s c.mem ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written=c.written∪regCells s := by
  induction s generalizing c with
  | nil => simp [run,regEval,regCells]
  | cons a xs ih =>
    have inst : Q[c.pc]?=some a.instr := by simpa using code 0 (by simp)
    let d:=c.assign a.dst (a.op.eval (c.mem a.left) (c.mem a.right))
    have one : step Q ω c=d := by
      obtain ⟨op,k,u,v⟩:=a
      cases op <;> simp [step,inst,Assignment.instr,RegOp.eval,d] at *
    have tail : ∀ i< xs.length,Q[d.pc+i]?=(xs[i]?.map Assignment.instr) := by
      intro i hi
      simpa [d,Config.assign,Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using code (i+1) (by simpa)
    have rest:=ih d tail
    dsimp only at rest ⊢
    rw [List.length_cons,show xs.length+1=1+xs.length by omega,run_add]
    rw [show run Q ω c 1=d from one]
    obtain ⟨pc,mem,inp,out,cur,wr⟩:=rest
    refine ⟨by rw [pc]; dsimp [d,Config.assign]; omega,mem,inp,out,cur,?_⟩
    rw [wr]
    simp [d,Config.assign,regCells,Finset.union_insert]

end ExactPatternStream.MachineProof
end

/- Stage.LinearEvaluation -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92LinearEvaluation_step_local {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) {P : Program} {I : Instr}
    (lookup : P[c.pc]?=some I) (ok : isStraight I=true) :
    step P ω c=localInstruction ω c I ∧ (step P ω c).pc=c.pc+1 := by
  cases I <;> simp [isStraight] at ok <;> simp [localInstruction,atBase,step,lookup,Config.assign]

theorem run_instruction_fold {w : ℕ} (ω : ℕ → BitVec w) (P body : Program) (c : Config w)
    (lookup : ∀ i, i < body.length → P[c.pc+i]?=body[i]?)
    (straight : body.all isStraight=true) :
    run P ω c body.length=body.foldl (localInstruction ω) c := by
  induction body generalizing c with
  | nil => rfl
  | cons op ops ih =>
    have li : P[c.pc]?=some op := by simpa using lookup 0 (by simp)
    simp only [List.all_cons,Bool.and_eq_true] at straight
    obtain ⟨act,pc⟩:=lemma92LinearEvaluation_step_local ω c li straight.1
    rw [List.length_cons,run_succ_first,List.foldl_cons,←act]
    apply ih _ _ straight.2
    intro i hi
    have l:=lookup (i+1) (by simpa using hi)
    simpa [pc,Nat.add_assoc,Nat.add_comm 1 i] using l

theorem own_instruction_fold {w : ℕ} (ω : ℕ → BitVec w) (body : Program) (c : Config w)
    (pc : c.pc=0) (straight : body.all isStraight=true) :
    run body ω c body.length=body.foldl (localInstruction ω) c :=
  run_instruction_fold ω body body c (by simp [pc]) straight

end ExactPatternStream.MachineProof
end

/- Stage.HashReaderPacked -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

theorem lowBits_bit {w q : ℕ} (hq : q ≤ w) (j : ℕ) : (lowBits w q).getLsbD j=decide (j < q) := by
  rw [lowBits,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes]
  rw [decide_eq_decide]
  omega

theorem windowBits_bit {w o q : ℕ} (lo hi : BitVec w) (ho : o < w) (hq : q ≤ w) (j : ℕ) :
    (windowBits lo hi o q).getLsbD j =
      if j < q then if o+j < w then lo.getLsbD (o+j) else hi.getLsbD (o+j-w) else false := by
  rw [windowBits,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,lowBits_bit hq]
  by_cases hj : j < q
  · have jw : j < w := by omega
    by_cases h : o+j < w
    · simp [hj,h,jw,show j < w-o by omega]
    · simp [hj,h,jw,show ¬j < w-o by omega,BitVec.getLsbD_of_ge lo _ (by omega : w ≤ o+j),
        show j-(w-o)=o+j-w by omega]
  · simp [hj]

theorem heap_window {w : ℕ} (hw : 0 < w) (mem : ℕ→BitVec w) (base i q : ℕ) (hq : q ≤ w) (j : ℕ) :
    (windowBits (mem (base+i/w)) (mem (base+i/w+1)) (i%w) q).getLsbD j =
      (if j < q then readBit mem base (i+j) else false) := by
  have ho:=Nat.mod_lt i hw
  rw [windowBits_bit _ _ ho hq]
  by_cases hj : j < q
  · rw [if_pos hj,if_pos hj]
    have pos : i+j=i%w+j+(i/w)*w := by have e:=Nat.div_add_mod' i w; omega
    rw [readBit,pos,Nat.add_mul_div_right _ _ hw,Nat.add_mul_mod_self_right]
    by_cases small : i%w+j < w
    · simp [small,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]
    · have rem : (i%w+j-w) < w := by omega
      have mod : (i%w+j)%w=i%w+j-w := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt rem]
      have div : (i%w+j)/w=1 := by
        have upper : (i%w+j)/w<2 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
        have lower : 1≤(i%w+j)/w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        omega
      simp [small,mod,div]; congr 2 <;> omega
  · simp [hj]

theorem get_field_word {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1<2^w) :
    (run getFieldCode ω c 16).mem 7=windowBits (c.mem (base+i/w)) (c.mem (base+i/w+1)) (i%w) q := by
  have ho:=Nat.mod_lt i hw
  have one : (BitVec.ofNat w 1).toNat=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have val (a b : BitVec w) (leq : b.toNat ≤ a.toNat) : (a-b).toNat=a.toNat-b.toNat := by
    have hb:=b.isLt
    have ha:=a.isLt
    rw [BitVec.toNat_sub,show 2^w-b.toNat+a.toNat=2^w+(a.toNat-b.toNat) by omega]
    simp [Nat.mod_eq_of_lt (show a.toNat-b.toNat<2^w by omega)]
  have address : (c.mem 3+c.mem 1/c.mem 2).toNat=base+i/w := by
    simp [BitVec.toNat_add,BitVec.toNat_udiv,bs,ix,sw,Nat.mod_eq_of_lt (show base+i/w<2^w by omega)]
  have next : (c.mem 3+c.mem 1/c.mem 2+1).toNat=base+i/w+1 := by
    rw [BitVec.toNat_add,address]; simp [one,Nat.mod_eq_of_lt cap]
  have nextNat : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat+1)%2^w=base+i/w+1 := by
    rw [bs,ix,sw,Nat.mod_eq_of_lt cap]
  have off : (c.mem 1%c.mem 2).toNat=i%w := by simp [BitVec.toNat_umod,ix,sw]
  have delta : (c.mem 2-c.mem 1%c.mem 2).toNat=w-i%w := by
    rw [val _ _ (by rw [off,sw]; omega),off,sw]
  have shift : (c.mem 2-c.mem 4).toNat=w-q := by
    rw [val _ _ (by rw [field,sw]; exact hq),sw,field]
  have r0 (k : ℕ) (hk : k < 11) : k≠base+i/w :=
    (hk.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have r1 (k : ℕ) (hk : k < 11) : k≠base+i/w+1 :=
    (hk.trans_le (safe.trans ((Nat.le_add_right base (i/w)).trans (Nat.le_succ _)))).ne
  have a0 (k : ℕ) (hk : k < 11) : base+i/w≠k := Ne.symm (r0 k hk)
  have a1 (k : ℕ) (hk : k < 11) : base+i/w+1≠k := Ne.symm (r1 k hk)
  rw [show 16=getFieldCode.length by rfl,own_instruction_fold ω getFieldCode c pc (by decide)]
  simp [getFieldCode,localInstruction,atBase,step,Config.assign,Function.update,BitVec.udiv_eq,
    BitVec.umod_eq,address,next,nextNat,off,shift,delta,a0,a1,r0,r1,BitVec.neg_one_eq_allOnes,
    Nat.mod_eq_of_lt cap,windowBits,lowBits]

theorem packed_field_read {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1<2^w) (j : ℕ) :
    ((run getFieldCode ω c 16).mem 7).getLsbD j=if j < q then readBit c.mem base (i+j) else false := by
  rw [get_field_word hw hq ω c pc ix sw bs field safe cap,heap_window hw _ _ _ _ hq]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderPackedWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92HashReaderPackedWrite_masked_bit {w : ℕ} (old mask src : BitVec w) (j : ℕ) :
    (maskedWord old mask src).getLsbD j=if mask.getLsbD j then src.getLsbD j else old.getLsbD j := by
  cases a : old.getLsbD j <;> cases b : mask.getLsbD j <;> cases d : src.getLsbD j <;>
    simp [maskedWord,a,b,d]

theorem write_window_lo {w q : ℕ} (hq : q ≤ w) (lo hi src : BitVec w) (o j : ℕ) (hj : j < w) :
    ((writeWindow lo hi src o q).1).getLsbD j=
      if o ≤ j ∧ j < o+q then src.getLsbD (j-o) else lo.getLsbD j := by
  simp only [writeWindow,lemma92HashReaderPackedWrite_masked_bit,BitVec.getLsbD_shiftLeft,hj,decide_true,Bool.true_and,lowBits_bit hq]
  by_cases h : j < o
  · simp [h,(Nat.not_le.mpr h)]
  · by_cases hi : j < o+q
    · simp [h,hi,show o ≤ j by omega,show j-o < q by omega]
    · simp [h,hi,show ¬j-o < q by omega]

theorem write_window_hi {w q : ℕ} (hq : q ≤ w) (lo hi src : BitVec w) (o j : ℕ) :
    ((writeWindow lo hi src o q).2).getLsbD j=
      if w-o+j < q then src.getLsbD (w-o+j) else hi.getLsbD j := by
  simp [writeWindow,lemma92HashReaderPackedWrite_masked_bit,lowBits_bit hq]

theorem write_field_bit {w : ℕ} (hw : 0 < w) (mem : ℕ→BitVec w) (base i q : ℕ)
    (src : BitVec w) (hq : q ≤ w) (j : ℕ) :
    readBit (writeField mem base i q src) base j =
      if i ≤ j ∧ j < i+q then src.getLsbD (j-i) else readBit mem base j := by
  have hi:=Nat.mod_lt i hw
  have hj:=Nat.mod_lt j hw
  have di:=Nat.div_add_mod' i w
  have dj:=Nat.div_add_mod' j w
  by_cases same : j/w=i/w
  · have addr : base+j/w=base+i/w := by rw [same]
    have memE : writeField mem base i q src (base+j/w) =
        (writeWindow (mem (base+i/w)) (mem (base+i/w+1)) src (i%w) q).1 := by
      rw [addr]
      simp [writeField, Nat.ne_of_lt (Nat.lt_succ_self (base+i/w))]
    rw [same] at dj
    have eq : (i%w ≤ j%w ∧ j%w < i%w+q) ↔ (i ≤ j ∧ j < i+q) := by omega
    have diff : j%w-i%w=j-i := by omega
    unfold readBit
    rw [memE,write_window_lo hq _ _ _ _ _ hj]
    simp only [eq]
    rw [diff,addr]
  by_cases next : j/w=i/w+1
  · have addr : base+j/w=base+i/w+1 := by omega
    have memE : writeField mem base i q src (base+j/w) =
        (writeWindow (mem (base+i/w)) (mem (base+i/w+1)) src (i%w) q).2 := by
      rw [addr]
      simp [writeField]
    rw [next,Nat.add_mul,one_mul] at dj
    have eq : w-i%w+j%w < q ↔ i ≤ j ∧ j < i+q := by omega
    have diff : w-i%w+j%w=j-i := by omega
    unfold readBit
    rw [memE,write_window_hi hq]
    simp only [eq]
    rw [diff,addr]
  have ne0 : base+j/w≠base+i/w := by omega
  have ne1 : base+j/w≠base+i/w+1 := by omega
  have out : ¬(i ≤ j ∧ j < i+q) := by
    rintro ⟨hle,hrt⟩
    have jm : i/w ≤ j/w := Nat.div_le_div_right hle
    have upper : j/w ≤ i/w+1 := by
      have bound : j<(i/w+2)*w := by rw [Nat.add_mul]; omega
      have v: j/w < i/w+2 := (Nat.div_lt_iff_lt_mul hw).mpr bound
      omega
    omega
  simp [readBit,writeField,Function.update_of_ne ne1,Function.update_of_ne ne0,out]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem put_field_words {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (fw : (c.mem 4).toNat=q)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w) (r : ℕ) (hr : 16 ≤ r) :
    (run putFieldCode ω c 26).mem r = writeField c.mem base i q (c.mem 15) r := by
  have ho:=Nat.mod_lt i hw
  have one : (BitVec.ofNat w 1).toNat=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have val (a b : BitVec w) (leq : b.toNat ≤ a.toNat) : (a-b).toNat=a.toNat-b.toNat := by
    have hb:=b.isLt
    have ha:=a.isLt
    rw [BitVec.toNat_sub,show 2^w-b.toNat+a.toNat=2^w+(a.toNat-b.toNat) by omega]
    simp [Nat.mod_eq_of_lt (show a.toNat-b.toNat<2^w by omega)]
  have address : (c.mem 3+c.mem 1/c.mem 2).toNat=base+i/w := by
    simp [BitVec.toNat_add,BitVec.toNat_udiv,bs,ix,sw,Nat.mod_eq_of_lt (show base+i/w<2^w by omega)]
  have next : (c.mem 3+c.mem 1/c.mem 2+1).toNat=base+i/w+1 := by
    rw [BitVec.toNat_add,address]; simp [one,Nat.mod_eq_of_lt cap]
  have nextNat : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat+1)%2^w=base+i/w+1 := by
    rw [bs,ix,sw,Nat.mod_eq_of_lt cap]
  have off : (c.mem 1%c.mem 2).toNat=i%w := by simp [BitVec.toNat_umod,ix,sw]
  have delta : (c.mem 2-c.mem 1%c.mem 2).toNat=w-i%w := by
    rw [val _ _ (by rw [off,sw]; omega),off,sw]
  have shift : (c.mem 2-c.mem 4).toNat=w-q := by
    rw [val _ _ (by rw [fw,sw]; exact hq),sw,fw]
  have r0 (k : ℕ) (hk : k < 16) : k≠base+i/w :=
    (hk.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have r1 (k : ℕ) (hk : k < 16) : k≠base+i/w+1 :=
    (hk.trans_le (safe.trans ((Nat.le_add_right base (i/w)).trans (Nat.le_succ _)))).ne
  have a0 (k : ℕ) (hk : k < 16) : base+i/w≠k := Ne.symm (r0 k hk)
  have a1 (k : ℕ) (hk : k < 16) : base+i/w+1≠k := Ne.symm (r1 k hk)
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  have reg (k : ℕ) (hk : k < 16) : r≠k := (hk.trans_le hr).ne.symm
  by_cases e : r=base+i/w <;> by_cases f : r=base+i/w+1
  · omega
  all_goals simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,BitVec.udiv_eq,
    BitVec.umod_eq,address,next,nextNat,off,shift,delta,a0,a1,r0,r1,BitVec.neg_one_eq_allOnes,
    Nat.mod_eq_of_lt cap,writeField,
    writeWindow,maskedWord,lowBits,e,f,reg]

theorem packed_field_write {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (fw : (c.mem 4).toNat=q)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w) (j : ℕ) :
    readBit (run putFieldCode ω c 26).mem base j =
      if i ≤ j ∧ j < i+q then (c.mem 15).getLsbD (j-i) else readBit c.mem base j := by
  rw [←write_field_bit hw c.mem base i q (c.mem 15) hq j]
  unfold readBit
  rw [put_field_words hw hq ω c pc ix sw bs fw safe cap _ (safe.trans (Nat.le_add_right _ _))]

end ExactPatternStream.HashProof
end

/- Stage.PackedFieldStoreFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92PackedFieldStoreFrame_put_field_straight (I : Instr) (h : I ∈ putFieldCode) :
    FallThrough I := by
  simp only [putFieldCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem lemma92PackedFieldStoreFrame_put_field_local_frame {w base i : ℕ} (hw : 0< w)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0) (index : (c.mem 1).toNat=i)
    (width : (c.mem 2).toNat=w) (area : (c.mem 3).toNat=base) (safe : 16≤ base)
    (cap : base+i/w+1<2^w) :
    let d := run putFieldCode ω c 26
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.written ⊆ c.written∪putFieldCells base i w := by
  have address : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat)%2^w=base+i/w := by
    rw [index,width,area,Nat.mod_eq_of_lt (by omega)]
  have scratch (r : ℕ) (hr : r<16) : r≠base+i/w :=
    (hr.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have writer (r : ℕ) (hr : r<16) : r∈c.written∪putFieldCells base i w :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr hr))
  have word0 : base+i/w ∈ c.written∪putFieldCells base i w := by simp [putFieldCells]
  have word1 : base+i/w+1 ∈ c.written∪putFieldCells base i w := by simp [putFieldCells]
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,
    BitVec.udiv_eq,address,Nat.mod_eq_of_lt cap,BitVec.toNat_one hw,scratch,Finset.insert_subset_iff,word0,word1,writer,
    Finset.subset_union_left]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in

theorem inline_packed_field_store {Q : Program} {w entry base i q : ℕ}
    (code : ∀ j<26,Q[entry+j]?=putFieldCode[j]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 0< w) (hq : q≤ w) (index : (c.mem 1).toNat=i) (width : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 16≤ base) (cap : base+i/w+1<2^w) :
    let d := run Q ω c 26
    d.pc=entry+26 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,readBit d.mem base j =
      if i ≤ j ∧ j < (i + q) then (c.mem 15).getLsbD (j-i) else readBit c.mem base j) ∧
    (∀ a∉putFieldCells base i w,d.mem a=c.mem a) ∧
    ∀ t≤26,(run Q ω c t).written ⊆ c.written∪putFieldCells base i w := by
  let z : Config w := {c with pc:=0}
  have start : atBase entry z=c := by cases c; simp_all [z,atBase]
  obtain ⟨loc,halt⟩ := inline_block ω (base:=entry) (Q:=putFieldCode)
    code lemma92PackedFieldStoreFrame_put_field_straight z rfl 26 (by decide)
  rw [start] at loc
  obtain ⟨input,output,coin,writes⟩ := lemma92PackedFieldStoreFrame_put_field_local_frame hw ω z rfl index width area safe cap
  have bits (j : ℕ) :=
    packed_field_write hw hq ω z rfl index width area field safe cap j
  have keeps (a : ℕ) (away : a∉putFieldCells base i w) :
      (run putFieldCode ω z 26).mem a=z.mem a := by
    have outside : 16≤ a ∧ a≠base+i/w ∧ a≠base+i/w+1 := by
      simpa [putFieldCells,not_lt,and_assoc,and_comm,and_left_comm] using away
    rw [put_field_words hw hq ω z rfl index width area field safe cap a outside.1]
    simp [writeField,Function.update_of_ne outside.2.1,Function.update_of_ne outside.2.2]
  generalize hResult : run putFieldCode ω z 26 = result at loc halt input output coin writes bits keeps
  dsimp only
  rw [loc]
  refine ⟨congrArg (entry+·) halt,input,output,coin,bits,keeps,?_⟩
  intro t ht
  apply (run_written_mono Q ω c ht).trans
  rw [loc]
  exact writes

end ExactPatternStream.HashProof
end

/- Stage.ReportCompletionRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem regEval_preserves {w : ℕ} (ops : List Assignment) (mem : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops mem i = mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at outside
    rw [show regEval (a::ops) mem = regEval ops (a.apply mem) from rfl,
      ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

end ExactPatternStream.MachineProof
end

/- Stage.PackedFieldReadFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92PackedFieldReadFrame_get_field_straight (I : Instr) (h : I∈getFieldCode) :
    FallThrough I := by
  simp only [getFieldCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

private theorem lemma92PackedFieldReadFrame_get_field_local_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run getFieldCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ a∉getFieldCells,d.mem a=c.mem a) ∧ d.written⊆c.written∪getFieldCells := by
  have once (z : Config w) :
      let d := step getFieldCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ a∉getFieldCells,d.mem a=z.mem a) ∧ d.written⊆z.written∪getFieldCells := by
    cases f : getFieldCode[z.pc]? with
    | none => simp [step,f,Finset.subset_union_left]
    | some I =>
      have found := List.mem_of_getElem? f
      simp only [getFieldCode,List.mem_cons,List.not_mem_nil,or_false] at found
      have changeReg (r : ℕ) (v : BitVec w) (dst : r∈getFieldCells) :
          let d := z.assign r v
          d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
          (∀ a∉getFieldCells,d.mem a=z.mem a) ∧ d.written⊆z.written∪getFieldCells := by
        refine ⟨rfl,rfl,rfl,?_,?_⟩
        · intro a away
          have ne : a≠r := fun h=> away (h.symm ▸ dst)
          exact Function.update_of_ne ne _ _
        · change insert r z.written⊆z.written∪getFieldCells
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ dst,Finset.subset_union_left⟩
      rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [step, f]; exact changeReg 5 _ (by decide)
      · rw [step, f]; exact changeReg 5 _ (by decide)
      · rw [step, f]; exact changeReg 6 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 8 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 10 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 10 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _=> rfl,Finset.subset_union_left⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨inp,out,coin,keep,writes⟩ := once (run getFieldCode ω c t)
    refine ⟨inp.trans ih.1,out.trans ih.2.1,coin.trans ih.2.2.1,
      fun a ha=>(keep a ha).trans (ih.2.2.2.1 a ha),?_⟩
    exact writes.trans (Finset.union_subset ih.2.2.2.2 Finset.subset_union_right)

theorem inline_packed_field_read {Q : Program} {w entry base i q : ℕ}
    (code : ∀ j < 16,Q[entry+j]?=getFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 0 < w) (hq : q ≤ w) (index : (c.mem 1).toNat=i) (width : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1 < 2^w) :
    let d := run Q ω c 16
    d.pc=entry+16 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,(d.mem 7).getLsbD j = if j < q then readBit c.mem base (i+j) else false) ∧
    (∀ a∉getFieldCells,d.mem a=c.mem a) ∧
    ∀ t ≤ 16,(run Q ω c t).written⊆c.written∪getFieldCells := by
  let z : Config w := {c with pc:=0}
  have start : atBase entry z=c := by cases c; simp_all [z,atBase]
  obtain ⟨loc,halt⟩ := inline_block ω (base:=entry) (Q:=getFieldCode)
    code lemma92PackedFieldReadFrame_get_field_straight z rfl 16 (by decide)
  rw [start] at loc
  obtain ⟨input,output,coin,keeps,writes⟩ := lemma92PackedFieldReadFrame_get_field_local_frame ω z 16
  have bits (j : ℕ) := packed_field_read hw hq ω z rfl index width area field safe cap j
  generalize state : run getFieldCode ω z 16 = d at loc halt input output coin keeps writes bits
  dsimp only
  rw [loc]
  refine ⟨congrArg (entry+·) halt,input,output,coin,bits,keeps,?_⟩
  intro t ht
  apply (run_written_mono Q ω c ht).trans
  rw [loc]
  exact writes

end ExactPatternStream.HashProof
end

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem signed_compare {w : ℕ} (x y : BitVec w)
    (hx : 2*x.toNat<2^w) (hy : 2*y.toNat<2^w) :
    (x-y).msb=decide (x.toNat< y.toNat) := by
  by_cases lt : x.toNat< y.toNat
  · rw [decide_eq_true lt,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false lt,BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
    omega

end ExactPatternStream.MachineProof
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

theorem copyBank_cells (src dst n a : ℕ) :
    a ∈ regCells (copyBank src dst n) ↔ dst ≤ a ∧ a < dst+n := by
  induction n with
  | zero => simp [regCells,copyBank]
  | succ n ih =>
    have step : regCells (copyBank src dst (n+1))=insert (dst+n) (regCells (copyBank src dst n)) := by
      ext j
      simp [regCells,copyBank,or_comm]
    rw [step,Finset.mem_insert,ih]
    omega

theorem copyBank_image {w src dst n : ℕ} (mem : ℕ → BitVec w)
    (apart : src+n ≤ dst ∨ dst+n ≤ src) :
    (∀ i < n, regEval (copyBank src dst n) mem (dst+i)=mem (src+i)) ∧
    ∀ a, a < dst ∨ dst+n ≤ a → regEval (copyBank src dst n) mem a=mem a := by
  induction n with
  | zero => simp [copyBank,regEval]
  | succ n ih =>
    obtain ⟨copied,other⟩ := ih (by omega)
    have last : regEval (copyBank src dst n) mem (src+n)=mem (src+n) := other _ (by omega)
    have update : regEval (copyBank src dst (n+1)) mem =
        Function.update (regEval (copyBank src dst n) mem) (dst+n) (mem (src+n)) := by
      simp [copyBank,regEval,List.foldl_append,Assignment.apply,RegOp.eval,regEval] at last ⊢
      rw [last]
    rw [update]
    constructor
    · intro i hi
      by_cases e : i=n
      · subst i; simp
      · rw [Function.update_of_ne (by omega : dst+i≠dst+n)]
        exact copied i (by omega)
    · intro a ha
      rw [Function.update_of_ne (by omega : a≠dst+n)]
      exact other a (by omega)

theorem copy_register_bank {Q : Program} {w src dst n : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (apart : src+n ≤ dst ∨ dst+n ≤ src)
    (code : ∀ i < n, Q[c.pc+i]?=(copyBank src dst n)[i]?.map Assignment.instr) :
    let d := run Q ω c n
    d.pc=c.pc+n ∧ (∀ i < n, d.mem (dst+i)=c.mem (src+i)) ∧
      (∀ a, a < dst ∨ dst+n ≤ a → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ a, a ∈ d.written ↔ a ∈ c.written ∨ dst ≤ a ∧ a < dst+n := by
  obtain ⟨pc,view,inp,out,cur,foot⟩ := reg_circuit Q ω (copyBank src dst n) c (by simpa using code)
  simp only [copyBank_length] at pc view inp out cur foot
  obtain ⟨copied,other⟩ := copyBank_image c.mem apart
  exact ⟨pc,fun i hi => view ▸ copied i hi,fun a ha => view ▸ other a ha,inp,out,cur,
    fun a => by rw [foot,Finset.mem_union,copyBank_cells]⟩

end ExactPatternStream.MachineProof
end

/- Stage.PatternPassBootstrapValues -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem boot_precision (m σ : ℕ) (pos : 0< bigL σ m) : kCnt σ m=Nat.clog 2 (bigL σ m)+2 := by
  have twice (a : ℕ) (ha : 0< a) : Nat.clog 2 (2*a)=Nat.clog 2 a+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*a)]
    rw [show (2*a+2-1)/2=a by omega]
  change Nat.clog 2 (4*bigL σ m)=_
  rw [show 4*bigL σ m=2*(2*bigL σ m) by omega,twice _ (by omega),twice _ pos]

end ExactPatternStream.ImplementationProof
end

/- Stage.StackPaddingLoop -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem pad_zero_digit (k N : ℕ) : cellDigit (pack k N (0,0))=1 := by
  simp [cellDigit,pack]

end ExactPatternStream.CounterProof
end

/- Stage.ShortRecordCallCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof

theorem record_move {w : ℕ} {Q : Program} (tape : ℕ→BitVec w) (c : Config w) (dst src : ℕ)
    (site : Q[c.pc]?=some (.bor dst src src)) :
    let d := run Q tape c 1
    d.pc=c.pc+1 ∧ d.mem dst=c.mem src ∧ (∀ x,x≠dst→d.mem x=c.mem x) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written=insert dst c.written := by
  dsimp only
  rw [run_succ,run_zero,step,site]
  simp [Config.assign]
  exact fun x hx=> Function.update_of_ne hx _ _

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBankArgs -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

theorem prepare_short_bank {P : Program} {w σ m i c base start bits : ℕ} (ω : ℕ→BitVec w)
    (a : Config w) (placed : ∀ j<12,P[a.pc+j]?=shortBankArgs[j]?.map Assignment.instr)
    (args : ShortBankArgs a σ m i c base start bits) (hw : 0< w)
    (room : start+2*countHashBits σ m i c < 2^w) (len : (c+2)*bits ≤ w) :
    let z:=run P ω a 12
    z.pc=a.pc+12 ∧ (z.mem 1).toNat=start+countHashBits σ m i c ∧ (z.mem 2).toNat=w ∧
      (z.mem 3).toNat=base ∧ (z.mem 4).toNat=(c+2)*bits ∧ z.mem 15=a.mem 41 ∧ z.mem 42=a.mem 1 ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,16≤ j→j≠42→z.mem j=a.mem j) ∧ z.written ⊆ a.written∪(Finset.range 16∪{42}) := by
  let z:=run P ω a 12
  obtain ⟨pc,mem,ins,outs,coin,writes⟩:=reg_circuit P ω shortBankArgs a placed
  change z.mem=regEval shortBankArgs a.mem at mem
  have dep : a.mem 31=BitVec.ofNat w (Nat.clog 2 (c+2)) := by rw [←args.depth]; simp
  have factor : (a.mem 34*((a.mem 31+a.mem 31+a.mem 31)+a.mem 35)).toNat=2*countHashBits σ m i c := by
    rw [args.scale,args.root,dep,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_mul,BitVec.toNat_ofNat]
    have eqn : 340*hashB σ m*(Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0))=
      2*countHashBits σ m i c := by unfold countHashBits; ring
    rw [eqn,Nat.mod_eq_of_lt (by omega)]
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have half : ((a.mem 34*((a.mem 31+a.mem 31+a.mem 31)+a.mem 35)) >>> (1:BitVec w).toNat).toNat=countHashBits σ m i c := by
    rw [BitVec.toNat_ushiftRight,one,factor,Nat.shiftRight_eq_div_pow]; omega
  have ptr : (a.mem 1).toNat=start := by rw [args.pointer,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have endPtr : (a.mem 1+((a.mem 34*((a.mem 31+a.mem 31+a.mem 31)+a.mem 35)) >>> (1:BitVec w).toNat)).toNat=start+countHashBits σ m i c := by
    rw [BitVec.toNat_add,ptr,half,Nat.mod_eq_of_lt (by omega)]
  have lenFit := len.trans_lt (Nat.lt_two_pow_self)
  have width : (a.mem 33*a.mem 36).toNat=(c+2)*bits := by
    rw [BitVec.toNat_mul,args.arity,args.labelSize,Nat.mod_eq_of_lt lenFit]
  have lim : regCells shortBankArgs ⊆ Finset.range 16∪{42} := by decide
  dsimp only
  refine ⟨pc,?_,?_,?_,?_,?_,?_,ins,outs,coin,?_,?_⟩
  · change (z.mem 1).toNat=_
    rw [mem]
    simpa [shortBankArgs,regEval,Assignment.apply,RegOp.eval] using endPtr
  · change (z.mem 2).toNat=_
    rw [mem]; simpa [shortBankArgs,regEval,Assignment.apply,RegOp.eval] using args.word
  · change (z.mem 3).toNat=_
    rw [mem]; simpa [shortBankArgs,regEval,Assignment.apply,RegOp.eval] using args.heap
  · change (z.mem 4).toNat=_
    rw [mem]; simpa [shortBankArgs,regEval,Assignment.apply,RegOp.eval] using width
  · change z.mem 15=_
    rw [mem]; simp [shortBankArgs,regEval,Assignment.apply,RegOp.eval]
  · change z.mem 42=_
    rw [mem]; simp [shortBankArgs,regEval,Assignment.apply,RegOp.eval]
  · intro j hj h42
    change z.mem j=_
    rw [mem]
    exact regEval_preserves _ _ _ (fun h=> by simpa [Finset.mem_range,Nat.not_lt.mpr hj,h42] using lim h)
  · change (run P ω a shortBankArgs.length).written⊆_
    rw [writes]
    exact Finset.union_subset_union_right lim

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBank -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

private theorem lemma92ShortKeyBank_short_register_bits {w base : ℕ} {c d : Config w} (safe : 48≤ base)
    (keep : ∀ j,48≤ j→d.mem j=c.mem j) (j : ℕ) :
    readBit d.mem base j=readBit c.mem base j := by
  unfold readBit
  rw [keep _ (safe.trans (Nat.le_add_right ..))]

theorem save_short_bank {P : Program} {w σ m i c base start bits : ℕ} (ω : ℕ→BitVec w)
    (a : Config w) (placed : ∀ j<39,P[a.pc+j]?=saveShortBank[j]?)
    (args : ShortBankArgs a σ m i c base start bits) (safe : 48≤ base) (hw : 0< w)
    (room : start+2*countHashBits σ m i c < 2^w) (len : (c+2)*bits ≤ w) :
    let pos := start+countHashBits σ m i c
    let width := (c+2)*bits
    let cells := putFieldCells base pos w∪{42}
    base+pos/w+1<2^w →
    let d:=run P ω a 39
    d.pc=a.pc+39 ∧ d.mem 1=a.mem 1 ∧
      (∀ j,readBit d.mem base j=if pos≤ j ∧ j< pos+width
        then (a.mem 41).getLsbD (j-pos) else readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j,j∉cells→d.mem j=a.mem j) ∧ ∀ t≤39,(run P ω a t).written⊆a.written∪cells := by
  intro pos width cells cap
  let b:=run P ω a 12
  have prepareSite (j : ℕ) (hj : j<12) : P[a.pc+j]?=shortBankArgs[j]?.map Assignment.instr := by
    rw [placed _ (by omega),saveShortBank,List.append_assoc,List.getElem?_append_left (by simpa [shortBankArgs] using hj),List.getElem?_map]
  obtain ⟨pcB,ptr,word,heap,widthAt,payload,remember,inB,outB,coinB,frameB,writesB⟩ :=
    prepare_short_bank ω a prepareSite args hw room len
  have middle (j : ℕ) (hj : j<26) : P[a.pc+12+j]?=putFieldCode[j]? := by
    rw [Nat.add_assoc,placed (12+j) (by omega)]
    change (shortBankArgs.map Assignment.instr++(putFieldCode++[Instr.bor 1 42 42]))[12+j]?=_
    rw [List.getElem?_append_right (by change 12≤12+j; omega)]
    change (putFieldCode++[Instr.bor 1 42 42])[12+j-12]?=_
    rw [Nat.add_sub_cancel_left,List.getElem?_append_left (by exact hj)]
  obtain ⟨pcE,inE,outE,coinE,eBits,frameE,writesE⟩ :=
    inline_packed_field_store middle ω b pcB hw len ptr word heap widthAt (by omega) cap
  let e:=run P ω b 26
  have move : P[e.pc]?=some (.bor 1 42 42) := by rw [show e.pc=a.pc+38 from pcE,placed 38 (by decide)]; rfl
  obtain ⟨pcD,moved,frameD,inD,outD,coinD,writesD⟩:=record_move ω e 1 42 move
  let d:=run P ω e 1
  have lookup : 42∉putFieldCells base pos w := by
    have near := safe.trans (Nat.le_add_right base (pos/w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have originalBits : ∀ j,48≤ j→b.mem j=a.mem j := fun j hj=> frameB j (by omega) (by omega)
  have left : Finset.range 16∪{42} ⊆ cells :=
    Finset.union_subset_union_left (by exact Finset.subset_union_left : Finset.range 16⊆putFieldCells base pos w)
  have eBound : e.written⊆a.written∪cells := (writesE _ le_rfl).trans
    (Finset.union_subset (writesB.trans (Finset.union_subset_union_right left)) (Finset.subset_union_left.trans Finset.subset_union_right : putFieldCells base pos w⊆a.written∪cells))
  have dBound : d.written⊆a.written∪cells := by
    change d.written=insert 1 e.written at writesD
    rw [writesD,Finset.insert_subset_iff]
    refine ⟨?_,eBound⟩
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : 1∈Finset.range 16)))
  have total : run P ω a 39=d := by change run P ω a (12+(26+1))=_; rw [run_add,run_add]
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+1) pcE),moved.trans ((frameE _ lookup).trans remember),?_,inD.trans (inE.trans inB),
    outD.trans (outE.trans outB),coinD.trans (coinE.trans coinB),?_,fun t ht=>(run_written_mono P ω a ht).trans (total ▸ dBound)⟩
  · intro j
    rw [lemma92ShortKeyBank_short_register_bits safe (fun z hz=> frameD z (by omega)) j,eBits,payload,
      lemma92ShortKeyBank_short_register_bits safe originalBits j]
  · intro j hj
    have hh : j∉putFieldCells base pos w ∧ j∉({42}:Finset ℕ) := by simpa only [cells,Finset.mem_union,not_or] using hj
    have hge : 16≤ j := by
      by_contra! l
      exact hh.1 (Finset.mem_union_left _ (Finset.mem_range.mpr l))
    have h42 : j≠42 := by simpa only [Finset.mem_singleton] using hh.2
    exact (frameD j (by omega)).trans ((frameE j hh.1).trans (frameB j hge h42))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBankRecord -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

theorem short_bank_capacity {σ m i c bits : ℕ}
    (short : (c+2)*bits ≤ hashB σ m) :
    (c+2)*bits ≤ countHashBits σ m i c := by
  have large := Nat.clog_pos (b:=2) (n:=c+2) (by decide) (by omega)
  have factor : 1≤3*Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0) := by omega
  apply short.trans
  unfold countHashBits
  calc
    hashB σ m ≤ 170*hashB σ m := by omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ factor

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortGroupReset -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

theorem reset_counter_alpha {P : Program} {w base bank width depth : ℕ} (ω : ℕ→BitVec w)
    (a : Config w) (placed : ∀ j<36,P[a.pc+j]?=shortResetTail[j]?) (safe : 48≤ base)
    (word : (a.mem 25).toNat=w) (heap : (a.mem 26).toNat=base) (size : (a.mem 27).toNat=width)
    (off : (a.mem 30).toNat=bank) (height : (a.mem 31).toNat=depth) (fits : width+3≤ w) :
    let root:=bank+depth*width
    let cells:=putFieldCells base root w∪{42}
    root<2^w → base+root/w+1<2^w →
    let d:=run P ω a 36
    d.pc=a.pc+36 ∧ d.mem 1=a.mem 1 ∧
      (∀ j,readBit d.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j,j∉cells→d.mem j=a.mem j) ∧ ∀ s≤36,(run P ω a s).written⊆a.written∪cells := by
  intro root cells room cap
  let b:=run P ω a 9
  have st (j : ℕ) (hj : j<9) : P[a.pc+j]?=shortResetArgs[j]?.map Assignment.instr := by
    rw [placed _ (by omega),shortResetTail,List.append_assoc,List.getElem?_append_left (by simpa [shortResetArgs] using hj),List.getElem?_map]
  obtain ⟨pcB,mem,inB,outB,coinB,wrB⟩:=reg_circuit P ω shortResetArgs a st
  change b.mem=regEval shortResetArgs a.mem at mem
  have low : regCells shortResetArgs⊆Finset.range 16∪{42} := by decide
  have far (j : ℕ) (ge : 16≤ j) (other : j≠42) : b.mem j=a.mem j := by
    rw [mem]
    exact regEval_preserves _ _ _ (fun h=> by simpa [Finset.mem_range,Nat.not_lt.mpr ge,other] using low h)
  have cast {u v : ℕ} (eqn : (a.mem u).toNat=v) : a.mem u=BitVec.ofNat w v := by rw [←eqn];simp
  have actual : (a.mem 31*a.mem 27+a.mem 30).toNat=root := by
    rw [cast height,cast size,cast off,←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.add_comm,
      Nat.mod_eq_of_lt room]
  have three : (a.mem 27+1+1+1).toNat=width+3 := by
    have lim := fits.trans_lt Nat.lt_two_pow_self
    rw [cast size,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim]
  have addr : (b.mem 1).toNat=root := by rw [mem]; simpa [shortResetArgs,regEval,Assignment.apply,RegOp.eval] using actual
  have ww : (b.mem 2).toNat=w := by rw [mem]; simpa [shortResetArgs,regEval,Assignment.apply,RegOp.eval] using word
  have hh : (b.mem 3).toNat=base := by rw [mem]; simpa [shortResetArgs,regEval,Assignment.apply,RegOp.eval] using heap
  have field : (b.mem 4).toNat=width+3 := by rw [mem]; simpa [shortResetArgs,regEval,Assignment.apply,RegOp.eval] using three
  have digit : b.mem 15=1 := by rw [mem]; simp [shortResetArgs,regEval,Assignment.apply,RegOp.eval]
  have saved : b.mem 42=a.mem 1 := by rw [mem]; simp [shortResetArgs,regEval,Assignment.apply,RegOp.eval]
  have body (j : ℕ) (hj : j<26) : P[a.pc+9+j]?=putFieldCode[j]? := by
    rw [Nat.add_assoc,placed (9+j) (by omega)]
    change (shortResetArgs.map Assignment.instr++(putFieldCode++[Instr.bor 1 42 42]))[9+j]?=_
    rw [List.getElem?_append_right (by change 9≤9+j; omega)]
    change (putFieldCode++[Instr.bor 1 42 42])[9+j-9]?=_
    rw [Nat.add_sub_cancel_left,List.getElem?_append_left (by exact hj)]
  let e:=run P ω b 26
  obtain ⟨pcE,inE,outE,coinE,bits,preserve,writes⟩:=
    inline_packed_field_store body ω b pcB (by omega) fits addr ww hh field (by omega) cap
  have restore : P[e.pc]?=some (.bor 1 42 42) := by rw [show e.pc=a.pc+35 from pcE,placed 35 (by decide)];rfl
  obtain ⟨pcD,restored,keepD,inD,outD,coinD,wD⟩:=record_move ω e 1 42 restore
  let d:=run P ω e 1
  have hi := safe.trans (Nat.le_add_right base (root/w))
  have no42 : 42∉putFieldCells base root w := by
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or];omega
  have core : Finset.range 16⊆cells := Finset.subset_union_left.trans Finset.subset_union_left
  have cover : regCells shortResetArgs⊆cells := low.trans (Finset.union_subset core Finset.subset_union_right)
  have writeB : b.written⊆a.written∪cells := wrB.le.trans (Finset.union_subset_union_right cover)
  have writeE : e.written⊆a.written∪cells := (writes 26 le_rfl).trans
    (Finset.union_subset writeB (Finset.subset_union_left.trans Finset.subset_union_right))
  have finalWrites : d.written⊆a.written∪cells := by
    change d.written=insert 1 e.written at wD
    rw [wD,Finset.insert_subset_iff]; exact ⟨Finset.mem_union_right _ (core (by decide)),writeE⟩
  have total : run P ω a 36=d := by change run P ω a (9+(26+1))=_;rw [run_add,run_add]
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+1) pcE),restored.trans ((preserve _ no42).trans saved),?_,
    inD.trans (inE.trans inB),outD.trans (outE.trans outB),coinD.trans (coinE.trans coinB),?_,
    fun j hj=>(run_written_mono P ω a hj).trans (total ▸ finalWrites)⟩
  · intro j
    have ge:=safe.trans (Nat.le_add_right base (j/w))
    have x : readBit d.mem base j=readBit e.mem base j := by unfold readBit;rw [keepD _ (by omega)]
    have y : readBit b.mem base j=readBit a.mem base j := by unfold readBit;rw [far _ (by omega) (by omega)]
    rw [x,bits,y,digit]
    change (if root≤ j ∧ j< root+(width+3) then (1:BitVec w).getLsbD (j-root) else _) =
      (if root≤ j ∧ j< root+width+3 then decide (j=root) else _)
    rw [Nat.add_assoc root width 3]
    by_cases inside : root≤ j ∧ j< root+(width+3)
    · rw [if_pos inside,if_pos inside]
      change ((1:BitVec w).toNat).testBit (j-root)=_
      have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega : 0< w)
      rw [one]
      apply Bool.eq_iff_iff.mpr
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq]
      omega
    · rw [if_neg inside,if_neg inside]
  · intro j hj
    have split : j∉putFieldCells base root w ∧ j≠42 := by simpa only [cells,Finset.mem_union,not_or,Finset.mem_singleton] using hj
    have ge : 16≤ j := by by_contra! h; exact hj (core (Finset.mem_range.mpr h))
    exact (keepD _ (by omega)).trans ((preserve _ split.1).trans (far _ ge split.2))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortGroupStart -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

theorem start_short_group {P : Program} {w σ m i c base start bits bank width : ℕ} (ω : ℕ→BitVec w)
    (a : Config w) (placed : ∀ j<76,P[a.pc+j]?=shortGroupStart[j]?)
    (args : ShortBankArgs a σ m i c base start bits) (safe : 48≤ base)
    (off : (a.mem 30).toNat=bank) (size : (a.mem 27).toNat=width)
    (mode : (c+2)*bits≤ hashB σ m) (hashFit : hashB σ m≤ w) (tailFit : width+3≤ w) :
    let h:=countHashBits σ m i c
    let key:=start+h
    let root:=bank+Nat.clog 2 (c+2)*width
    let cells:=putFieldCells base key w∪(putFieldCells base root w∪({41,42}:Finset ℕ))
    start+2*h≤ bank → root<2^w → base+root/w+1<2^w →
    let d:=run P ω a 76
    d.pc=a.pc+76 ∧ d.mem 1=a.mem 1 ∧
      (∀ j,readBit d.mem base j=
        if root≤ j ∧ j< root+width+3 then decide (j=root)
        else if key≤ j ∧ j< key+(c+2)*bits then false else readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j,j∉cells→d.mem j=a.mem j) ∧ ∀ t≤76,(run P ω a t).written⊆a.written∪cells := by
  intro h key root cells sep enough cap
  let b:=a.assign 41 0
  have zero : run P ω a 1=b := by
    rw [show 1=0+1 from rfl,run_succ,run_zero,step,show P[a.pc]?=some (.sub 41 41 41) by simpa [shortGroupStart] using placed 0 (by decide)]
    simp [b]
  have pcB : b.pc=a.pc+1 := rfl
  have other (j : ℕ) (hj : j≠41) : b.mem j=a.mem j := Function.update_of_ne hj ..
  have argsB : ShortBankArgs b σ m i c base start bits := by
    constructor <;> first | rw [other _ (by decide)]; first
      | exact args.pointer | exact args.word | exact args.heap | exact args.depth | exact args.arity
      | exact args.scale | exact args.root | exact args.labelSize
  have saveSite (j : ℕ) (hj : j<39) : P[b.pc+j]?=saveShortBank[j]? := by
    rw [pcB,Nat.add_assoc,placed _ (by omega)]
    rw [shortGroupStart,List.append_assoc,List.getElem?_append_right (by change 1≤1+j; omega)]
    change (saveShortBank++shortResetTail)[1+j-1]?=_
    rw [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by exact hj)]
  have sep' : start+2*h≤ root := sep.trans (Nat.le_add_right ..)
  have keyBelow : key≤ root := by dsimp only [key];omega
  obtain ⟨pcE,ptrE,hashE,inE,outE,coinE,keepE,writeE⟩:=save_short_bank ω b saveSite argsB safe (by omega)
    (sep'.trans_lt enough) (mode.trans hashFit)
    ((Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right keyBelow) base)).trans_lt cap)
  let e:=run P ω b 39
  have site (j : ℕ) (hj : j<36) : P[e.pc+j]?=shortResetTail[j]? := by
    rw [show e.pc=a.pc+40 from pcE.trans (congrArg (·+39) pcB),Nat.add_assoc,placed _ (by omega)]
    rw [shortGroupStart,List.append_assoc,List.getElem?_append_right (by change 1≤40+j; omega)]
    change (saveShortBank++shortResetTail)[40+j-1]?=_
    rw [show 40+j-1=39+j by omega]
    rw [List.getElem?_append_right (by change 39≤39+j;omega)]
    change shortResetTail[39+j-39]?=_
    rw [Nat.add_sub_cancel_left]
  have wordSame (j : ℕ) (low : 16≤ j) (high : j≤31) : e.mem j=a.mem j := by
    apply (keepE j ?_).trans (other _ (by omega))
    change j∉putFieldCells base key w∪({42}:Finset ℕ)
    have bound:=safe.trans (Nat.le_add_right base (key/w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or];omega
  have val (j : ℕ) (low : 16≤ j) (high : j≤31) := congrArg BitVec.toNat (wordSame j low high)
  obtain ⟨pcD,ptrD,bitsD,ins,outs,coins,keepD,writesD⟩:=reset_counter_alpha ω e site safe
    ((val 25 (by decide) (by decide)).trans args.word) ((val 26 (by decide) (by decide)).trans args.heap)
    ((val 27 (by decide) (by decide)).trans size) ((val 30 (by decide) (by decide)).trans off)
    ((val 31 (by decide) (by decide)).trans args.depth) tailFit enough cap
  let d:=run P ω e 36
  have soft : Finset.range 16⊆cells := Finset.subset_union_left.trans Finset.subset_union_left
  have front : putFieldCells base key w∪{42}⊆cells :=
    Finset.union_subset Finset.subset_union_left ((by decide : ({42}:Finset ℕ)⊆{41,42}).trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have back : putFieldCells base root w∪{42}⊆cells :=
    Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_right)
      ((by decide : ({42}:Finset ℕ)⊆{41,42}).trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have in41 : 41∈cells := Finset.mem_union_right _ (Finset.mem_union_right _ (by decide))
  have boundB : b.written⊆a.written∪cells := Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ in41,Finset.subset_union_left⟩
  have boundE : e.written⊆a.written∪cells := (writeE 39 le_rfl).trans
    (Finset.union_subset boundB (front.trans Finset.subset_union_right))
  have total : run P ω a 76=d := by change run P ω a (1+(39+36))=_;rw [run_add,zero,run_add]
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+36) (pcE.trans (congrArg (·+39) pcB))),ptrD.trans (ptrE.trans (other _ (by decide))),
    ?_,ins.trans inE,outs.trans outE,coins.trans coinE,?_,?_⟩
  · intro j
    rw [bitsD,hashE]
    have bb : b.mem 41=0 := by simp [b,Config.assign]
    have same : readBit b.mem base j=readBit a.mem base j := by
      have ge:=safe.trans (Nat.le_add_right base (j/w))
      unfold readBit
      rw [other _ (by omega)]
    have zz : (0 : BitVec w).getLsbD (j-key)=false := by simp [BitVec.getLsbD]
    simpa only [bb,same] using congrArg (fun v=> if root≤ j ∧ j< root+width+3 then decide (j=root) else if key≤ j ∧ j< key+(c+2)*bits then v else readBit a.mem base j) zz
  · intro j hj
    exact (keepD _ (fun h=> hj (back h))).trans ((keepE _ (fun h=> hj (front h))).trans (other _ (fun h=> hj (h ▸ in41))))
  · intro j hj
    exact (run_written_mono P ω a hj).trans (total ▸ (writesD 36 le_rfl).trans (Finset.union_subset boundE (back.trans Finset.subset_union_right)))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortGroupStartImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof GroupReader HashProof CounterProof PackedRAM

theorem short_group_start_image {w h field width oldRoot base start : ℕ} (a d : Config w)
    (seed old : Fin h→Bool) (middle : List Bool) (q : AlphaState) (done spare : Bool)
    (fits : field≤ h) (positive : 0< width)
    (image : HeaderImage a base start (List.ofFn seed++(List.ofFn old++(middle++
      (counterField width oldRoot++List.ofFn (counterAlphaFlags q done spare)))))) :
    let key:=start+h
    let root:=start+h+h+middle.length
    (∀ j,readBit d.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root)
        else if key≤ j ∧ j< key+field then false else readBit a.mem base j) →
    HeaderImage d base start (List.ofFn seed++(List.ofFn (shortBankImage old field 0)++(middle++
      (counterField width 1++List.ofFn (counterAlphaFlags none done spare))))) := by
  intro key root writes
  obtain ⟨seedA,tailA⟩ := (header_image_append_iff ..).mp image
  obtain ⟨hashA,tailA⟩ := (header_image_append_iff ..).mp tailA
  obtain ⟨midA,tailA⟩ := (header_image_append_iff ..).mp tailA
  obtain ⟨_,flags⟩ := (header_image_append_iff ..).mp tailA
  have len (digit : ℕ) : (counterField width digit).length=width := List.length_ofFn
  simp only [List.length_ofFn] at hashA midA
  rw [len] at flags
  simp only [List.length_ofFn] at flags
  apply (header_image_append_iff ..).mpr
  refine ⟨?_,(header_image_append_iff ..).mpr ⟨?_,(header_image_append_iff ..).mpr ⟨?_,(header_image_append_iff ..).mpr ⟨?_,?_⟩⟩⟩⟩
  · intro j hj
    have bound : j< h := by simpa only [List.length_ofFn] using hj
    rw [writes,if_neg (by dsimp only [root];omega),if_neg (by dsimp only [key];omega)]
    exact seedA j hj
  · intro j hj
    have bound : j< h := by simpa only [List.length_ofFn] using hj
    simp only [List.length_ofFn]
    rw [writes,if_neg (by dsimp only [root];omega)]
    by_cases low : j< field
    · rw [if_pos (by dsimp only [key];omega)]
      simp [List.getElem?_ofFn,bound,shortBankImage,low]
    · rw [if_neg (by dsimp only [key];omega)]
      simpa [List.getElem?_ofFn,bound,shortBankImage,low] using hashA j (by simpa only [List.length_ofFn] using bound)
  · intro j hj
    simp only [List.length_ofFn]
    rw [writes,if_neg (by dsimp only [root];omega),if_neg (by dsimp only [key];omega)]
    exact midA j hj
  · intro j hj
    rw [len] at hj
    simp only [List.length_ofFn]
    change readBit d.mem base (root+j)=_
    rw [writes,if_pos (by omega)]
    have bit : (1:ℕ).testBit j=decide (j=0) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using (Nat.testBit_one_eq_true_iff_self_eq_zero (i:=j))
    simp [counterField,List.getElem?_ofFn,hj,bit]
  · intro j hj
    simp only [List.length_ofFn] at hj
    rw [len]
    simp only [List.length_ofFn]
    change readBit d.mem base (root+width+j)=_
    rw [writes]
    by_cases low : j<3
    · rw [if_pos (by omega),decide_eq_false (by omega)]
      interval_cases j <;> rfl
    · rw [if_neg (by omega),if_neg (by dsimp only [key,root];omega)]
      have val := flags j (by simpa only [List.length_ofFn] using hj)
      interval_cases j <;> first | contradiction | exact val | omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassVirgin -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

set_option maxRecDepth 5500
set_option maxHeartbeats 850000

theorem pattern_root_guard_run {w e fresh ready k base bank width depth digit : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (c : Config w) (site : PatternRootAt Q e fresh ready) (pc : c.pc=e)
    (pars : PadParameters w k base bank width depth c) (one : c.mem 8=1)
    (safe : 512≤ base) (signed : width+1≤ w) (fit : digit<2^width)
    (val : SlotsAt c.mem base (bank+depth*width) width [digit])
    (off : bank+depth*width<2^w) (addr : base+(bank+depth*width)/w+1<2^w) :
    ∃ t,let z:=run Q ω c t
      z.pc=(if digit=0 then fresh else ready) ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ i, i≠233 → (i < 408 ∨ 418≤ i) → z.mem i=c.mem i) ∧
      z.written⊆c.written∪Finset.range 418:=by
  let a:=run Q ω c 10
  obtain ⟨pa,save,af,ai,ao,ac,aw⟩:=copy_register_bank (src:=1) (dst:=408) (n:=10) ω c (Or.inl (by decide)) (pc ▸ site.save)
  have pa' : a.pc=e+10:=pa.trans (congrArg (·+10) pc)
  let b:=run Q ω a 5
  obtain ⟨pb,mb,bi,bo,bc,bw⟩:=reg_circuit Q ω patternRootArgs a (pa' ▸ site.args)
  change b.mem=regEval patternRootArgs a.mem at mb
  have pb' : b.pc=e+15:=pb.trans (congrArg (·+5) pa')
  have bf (i : ℕ) (h : 4< i) : b.mem i=a.mem i:=by
    rw [mb];apply regEval_preserves;simp [patternRootArgs,regCells];omega
  have getArg (i : ℕ) (h : i=25 ∨ i=26 ∨ i=27 ∨ i=30 ∨ i=31) : a.mem i=c.mem i:=af i (by omega)
  have values : (b.mem 1).toNat=bank+depth*width ∧ (b.mem 2).toNat=w ∧
      (b.mem 3).toNat=base ∧ (b.mem 4).toNat=width:=by
    have nat (i : ℕ) : c.mem i=BitVec.ofNat w (c.mem i).toNat:=by simp
    have at31 : c.mem 31=BitVec.ofNat w depth:=by rw [←pars.height];simp
    have at27 : c.mem 27=BitVec.ofNat w width:=by rw [←pars.field];simp
    have at30 : c.mem 30=BitVec.ofNat w bank:=by rw [←pars.start];simp
    rw [mb]
    simp [patternRootArgs,regEval,Assignment.apply,RegOp.eval,getArg 31 (by decide),getArg 30 (by decide),
      getArg 27 (by decide),getArg 25 (by decide),getArg 26 (by decide),pars.ww,pars.area,pars.field,
      at31,at30,at27,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,Nat.add_comm _ bank,
      Nat.mod_eq_of_lt off,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : width< w) Nat.lt_two_pow_self.le)]
  let d:=run Q ω b 16
  obtain ⟨pd,di,do',dc,bits,df,dw⟩:=inline_packed_field_read site.get ω b pb' (by omega) (by omega) values.1 values.2.1 values.2.2.1 values.2.2.2 (by omega) addr
  have heap (u : ℕ) : readBit b.mem base u=readBit c.mem base u:=by
    have high : 512≤ base+u/w:=safe.trans (Nat.le_add_right ..)
    rw [readBit,bf _ (by omega),af _ (by omega)];rfl
  have digitD : d.mem 7=BitVec.ofNat w digit:=slot_read_exact [] (slots_same [digit] val (fun u _=> heap u)) fit _ bits
  let f:=d.assign 233 (d.mem 7)
  have dpc : d.pc=e+31:=pd
  have mid : run Q ω d 1=f:=by change step Q ω d=f;simp [step,dpc,site.move,f]
  have fpc : f.pc=e+32:=congrArg (·+1) dpc
  have ff (i : ℕ) (h : i≠233) : f.mem i=d.mem i:=Function.update_of_ne h ..
  have df' (i : ℕ) (h : 10< i) : d.mem i=b.mem i:=df i (by simp [getFieldCells];omega)
  let g:=run Q ω f 10
  obtain ⟨pg,back,gf,gi,go',gc,gw⟩:=copy_register_bank (src:=408) (dst:=1) (n:=10) ω f (Or.inr (by decide)) (fpc ▸ site.restore)
  have gpc : g.pc=e+42:=pg.trans (congrArg (·+10) fpc)
  have source (i : ℕ) (h : i≠233) (bounds : i < 408 ∨ 418≤ i) : g.mem i=c.mem i:=by
    by_cases inBank : 1≤ i ∧ i≤10
    · have index : i=1+(i-1):=by omega
      conv_lhs => rw [index,back _ (by omega)]
      rw [ff _ (by omega),df' _ (by omega),bf _ (by omega),save _ (by omega)]
      rw [←index]
    · rw [gf _ (by omega),ff _ h]
      have ge : i=0 ∨ 10< i:=by omega
      rw [df _ (by simp [getFieldCells];omega)]
      have bk : b.mem i=a.mem i:=by rw [mb];apply regEval_preserves;simp [regCells,patternRootArgs];omega
      rw [bk,af _ (by omega)]
  have test : g.mem 233=BitVec.ofNat w digit:=by
    rw [gf _ (by decide)];simpa only [f,Config.assign,Function.update_self] using digitD
  have neg : (g.mem 233-g.mem 8).msb=decide (digit=0):=by
    rw [test,source 8 (by decide) (by decide),one]
    have hs:=slot_signed_bound fit signed
    have small : 1%2^w=1:=Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr (by omega))
    have big : 2<2^w:=(by omega : 2< base).trans (lt_of_le_of_lt (Nat.le_add_right base _ |>.trans (Nat.le_succ _)) addr)
    have oneNat : (1:BitVec w).toNat=1:=BitVec.toNat_one (by omega)
    rw [signed_compare (BitVec.ofNat w digit) (1:BitVec w) (by simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : digit<2^w)] using hs)
      (by simpa only [oneNat,Nat.mul_one] using big),oneNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : digit<2^w)]
    simp only [Nat.lt_one_iff]
  let t:=if digit=0 then 2 else 3
  let z:=run Q ω g t
  have end' : z.pc=(if digit=0 then fresh else ready) ∧ z.input=g.input ∧ z.output=g.output ∧ z.coinPos=g.coinPos ∧
      (∀ r,r≠233 → z.mem r=g.mem r) ∧ z.written=insert 233 g.written:=by
    by_cases hn : digit=0 <;> simp [z,t,hn,run,Function.iterate_succ_apply',step,Config.assign,gpc,site.test,site.yes,site.no,neg,Nat.add_assoc]
    all_goals intro r hr;exact Function.update_of_ne hr ..
  have all : run Q ω c (10+5+16+1+10+t)=z:=by rw [run_add,run_add,run_add,run_add,run_add,mid]
  have AC : a.written⊆c.written∪Finset.range 418:=by
    intro i hi;rcases (aw _).mp hi with past|lo;exact Finset.mem_union_left _ past;exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have BC : b.written⊆c.written∪Finset.range 418:=by rw [show b.written=_ from bw];exact Finset.union_subset AC ((by decide : regCells patternRootArgs⊆Finset.range 418).trans Finset.subset_union_right)
  have DC : d.written⊆c.written∪Finset.range 418:=(dw 16 le_rfl).trans (Finset.union_subset BC ((by decide : getFieldCells⊆Finset.range 418).trans Finset.subset_union_right))
  have FC : f.written⊆c.written∪Finset.range 418:=Finset.insert_subset (Finset.mem_union_right _ (by decide)) DC
  have GC : g.written⊆c.written∪Finset.range 418:=by
    intro i hi;rcases (gw _).mp hi with past|lo;exact FC past;exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  obtain ⟨zpc,zi,zo,zc,zf,zw⟩:=end'
  refine ⟨10+5+16+1+10+t,?_⟩
  dsimp only
  rw [all]
  exact ⟨zpc,zi.trans (gi.trans (di.trans (bi.trans ai))),zo.trans (go'.trans (do'.trans (bo.trans ao))),
    zc.trans (gc.trans (dc.trans (bc.trans ac))),fun i hi hc=>(zf _ hi).trans (source _ hi hc),zw ▸ Finset.insert_subset (Finset.mem_union_right _ (by decide)) GC⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizeFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

theorem pattern_protect_run {w e base : ℕ} {Q core : Program} (ω : ℕ→BitVec w) (a : Config w)
    (pc : a.pc=e) (site : PatternProtectAt Q e core) (safe : 512≤ base) (cells : Finset ℕ)
    (result : Config w→Prop) (stable : ∀ {b d},result b → (∀ u,readBit d.mem base u=readBit b.mem base u) → result d)
    (call : ∀ c : Config w,c.pc=e+48 → (∀ i,i < 408 ∨ 456≤ i → c.mem i=a.mem i) →
      ∃ t,let d:=run Q ω c t
        d.pc=e+48+core.length ∧ result d ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
        (∀ i,48≤ i → i < base → d.mem i=c.mem i) ∧ d.written⊆c.written∪cells) :
    ∃ t,let z:=run Q ω a t
      z.pc=e+48+core.length+48 ∧ result z ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ i,i < base → (i < 408 ∨ 456≤ i) → z.mem i=a.mem i) ∧ z.written⊆a.written∪(Finset.range 456∪cells):=by
  let b:=run Q ω a 48
  obtain ⟨bp,saved,bf,bi,bo,bc,bw⟩:=copy_register_bank (src:=0) (dst:=408) (n:=48) ω a (Or.inl (by decide)) (pc ▸ site.save)
  obtain ⟨t,dp,res,di,do',dc,df,dw⟩:=call b (bp.trans (congrArg (·+48) pc)) bf
  let d:=run Q ω b t
  let z:=run Q ω d 48
  obtain ⟨zp,back,zf,zi,zo,zc,zw⟩:=copy_register_bank (src:=408) (dst:=0) (n:=48) ω d (Or.inr (by decide)) (dp ▸ site.restore)
  have heap (u : ℕ) : readBit z.mem base u=readBit d.mem base u:=by
    rw [readBit,zf _ (Or.inr (lt_of_lt_of_le (by omega : 47< base) (Nat.le_add_right ..)))];rfl
  have all : run Q ω a (48+t+48)=z:=by rw [run_add,run_add]
  have keep (i : ℕ) (low : i < base) (apart : i < 408 ∨ 456≤ i) : z.mem i=a.mem i:=by
    by_cases h : i < 48
    · have restore : z.mem i=d.mem (408+i):=by simpa only [Nat.zero_add] using back i h
      rw [restore,df _ (by omega) (by omega),saved i h,Nat.zero_add]
    · exact (zf i (by omega)).trans ((df i (by omega) low).trans (bf i apart))
  let arena:=Finset.range 456∪cells
  have init : b.written⊆a.written∪arena:=by
    intro i hi;rcases (bw i).mp hi with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  have mid : d.written⊆a.written∪arena:=dw.trans (Finset.union_subset init (Finset.subset_union_right.trans Finset.subset_union_right))
  have cost : z.written⊆a.written∪arena:=by
    intro i hi;rcases (zw i).mp hi with h|h
    · exact mid h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  refine ⟨48+t+48,?_⟩
  dsimp only
  rw [all]
  exact ⟨zp.trans (congrArg (·+48) dp),stable res heap,zi.trans (di.trans bi),zo.trans (do'.trans bo),zc.trans (dc.trans bc),keep,cost⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassMode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader SeedRow

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5500 in
theorem pattern_mode_run {σ m i c w e short long : ℕ} {Q : Program} (ω : ℕ→BitVec w) (a : Config w)
    (pc : a.pc=e) (site : ∀ j<8,Q[e+j]?=(patternModeCode short long)[j]?)
    (positive : 0< bigL σ m) (arity : (a.mem 33).toNat=c+2)
    (bits : (a.mem 36).toNat=levelBits σ m i) (precision : (a.mem 28).toNat=kCnt σ m) (one : a.mem 8=1)
    (room : 2*((c+2)*levelBits σ m i+hashB σ m+4)<2^w) :
    let isShort:=(c+2)*levelBits σ m i≤ hashB σ m
    ∃ ticks,let z:=run Q ω a ticks
      z.pc=(if isShort then short else long) ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ r,r≠233 → r≠408 → r≠409 → z.mem r=a.mem r) ∧ z.written⊆a.written∪Finset.range 410:=by
  intro isShort
  let b:=run Q ω a 6
  have placed : ∀ j< patternModeOps.length,Q[a.pc+j]?=patternModeOps[j]?.map Assignment.instr:=by
    intro j hj
    rw [pc,site j (by change j<6 at hj;omega),patternModeCode,List.getElem?_append_left (by simpa using hj),List.getElem?_map]
  obtain ⟨bp,bm,bi,bo,bc,bw⟩:=reg_circuit Q ω patternModeOps a placed
  have start : b.pc=e+6:=bp.trans (congrArg (·+6) pc)
  change b.mem=regEval patternModeOps a.mem at bm
  let size:=(c+2)*levelBits σ m i
  let bLog:=Nat.clog 2 (bigL σ m)
  have hhash : hashB σ m=16*bLog:=rfl
  have hw : 0< w:=by by_contra! h;simp [show w=0 by omega] at room
  have val (r : ℕ) : a.mem r=BitVec.ofNat w (a.mem r).toNat:=by simp
  have at28 : a.mem 28=BitVec.ofNat w (bLog+2):=by rw [val 28,precision,boot_precision m σ positive]
  have at33 : a.mem 33=BitVec.ofNat w (c+2):=by rw [val 33,arity]
  have at36 : a.mem 36=BitVec.ofNat w (levelBits σ m i):=by rw [val 36,bits]
  have count : BitVec.ofNat w (bLog+2)-BitVec.ofNat w 2=BitVec.ofNat w bLog:=by rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel ..
  have multiply : ((BitVec.ofNat w bLog) <<< 4)=BitVec.ofNat w (hashB σ m):=by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,hhash,Nat.reducePow]
    rw [Nat.mod_eq_of_lt (by rw [hhash] at room;omega : bLog<2^w),Nat.mul_comm]
  have key : b.mem 233=BitVec.ofNat w (hashB σ m)-BitVec.ofNat w size:=by
    rw [bm]
    simp [patternModeOps,regEval,Assignment.apply,RegOp.eval,one,at28,at33,at36,count,
      show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,
      Nat.mod_eq_of_lt (by omega : 4<2^w),multiply,size]
  have sign : (b.mem 233).msb=decide (¬isShort):=by
    rw [key,signed_compare _ _ (by simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : hashB σ m<2^w)];omega)
      (by dsimp only [size];simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (c+2)*levelBits σ m i<2^w)];omega)]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : hashB σ m<2^w),
      Nat.mod_eq_of_lt (by dsimp [size];omega : size<2^w),isShort,Nat.not_le,size]
  have br : Q[e+6]?=some (.bltz 233 long):=site 6 (by decide)
  have jump : Q[e+7]?=some (.jmp short):=site 7 (by decide)
  let t:=if isShort then 2 else 1
  let z:= {b with pc:=if isShort then short else long}
  have last : run Q ω b t=z:=by by_cases yes : isShort <;> simp [t,z,run,Function.iterate_succ_apply',step,yes,sign,start,br,jump]
  have full : run Q ω a (6+t)=z:=by rw [run_add];exact last
  refine ⟨6+t,?_⟩
  dsimp only
  rw [full]
  refine ⟨rfl,bi,bo,bc,?_,?_⟩
  · intro r h₁ h₂ h₃
    change b.mem r=_
    rw [bm]
    apply regEval_preserves
    simp [regCells,patternModeOps,h₁,h₂,h₃]
  · change b.written⊆_
    rw [show b.written=_ from bw]
    exact Finset.union_subset_union_right (by decide)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalize -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

theorem normalize_short_row {σ m i c w e base start bits bank width : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e) (site : PatternProtectAt Q e shortGroupStart)
    (args : ShortBankArgs a σ m i c base start bits) (size : (a.mem 27).toNat=width)
    (off : (a.mem 30).toNat=bank) (safe : 512≤ base)
    (mode : (c+2)*bits≤ hashB σ m) (hashFit : hashB σ m≤ w) (tailFit : width+3≤ w) :
    let key:=start+countHashBits σ m i c
    let root:=bank+Nat.clog 2 (c+2)*width
    let cells:=putFieldCells base key w∪(putFieldCells base root w∪({41,42}:Finset ℕ))
    start+2*countHashBits σ m i c≤ bank → root<2^w → base+root/w+1<2^w →
    ∃ t,let z:=run Q ω a t
      z.pc=e+172 ∧
      (∀ j,readBit z.mem base j=
        if root≤ j ∧ j< root+width+3 then decide (j=root)
        else if key≤ j ∧ j< key+(c+2)*bits then false else readBit a.mem base j) ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ i,i < base → (i < 408 ∨ 456≤ i) → z.mem i=a.mem i) ∧ z.written⊆a.written∪(Finset.range 456∪cells):=by
  intro key root cells sep upper cap
  apply pattern_protect_run ω a pc site safe cells
    (fun z=>∀ j,readBit z.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else if key≤ j ∧ j< key+(c+2)*bits then false else readBit a.mem base j)
    (fun rel same j=>(same j).trans (rel j))
  intro b loc keep
  have argsB : ShortBankArgs b σ m i c base start bits:=by
    constructor <;> rw [keep _ (Or.inl (by decide))] <;> first
      | exact args.pointer | exact args.word | exact args.heap | exact args.depth | exact args.arity
      | exact args.scale | exact args.root | exact args.labelSize
  have heap (j : ℕ) : readBit b.mem base j=readBit a.mem base j:=by
    have high : 512≤ base+j/w:=safe.trans (Nat.le_add_right ..)
    rw [readBit,keep _ (Or.inr (by omega))];rfl
  obtain ⟨p,_,mask,inp,out,coin,frame,charge⟩:=start_short_group ω b
    (fun j hj=> by rw [loc];exact site.call j hj) argsB (by omega)
    ((congrArg BitVec.toNat (keep 30 (by decide))).trans off) ((congrArg BitVec.toNat (keep 27 (by decide))).trans size)
    mode hashFit tailFit sep upper cap
  refine ⟨76,p.trans (congrArg (·+76) loc),?_,inp,out,coin,?_,charge 76 le_rfl⟩
  · intro j;rw [mask,heap]
  · intro j low high
    apply frame
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    have atKey:=Nat.le_add_right base (key/w)
    have atRoot:=Nat.le_add_right base (root/w)
    dsimp only [root,key] at *
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizedGate -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem pattern_normalized_gate {w σ m i c e base bank width depth digit : ℕ} {Q : Program} {shortBody longBody : ℕ→Program}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e) (site : PatternNormalizedAt Q e shortBody longBody)
    (pars : PadParameters w (kCnt σ m) base bank width depth a) (one : a.mem 8=1)
    (positive : 0< bigL σ m) (arity : (a.mem 33).toNat=c+2) (bits : (a.mem 36).toNat=levelBits σ m i)
    (safe : 512≤ base) (room : 2*((c+2)*levelBits σ m i+hashB σ m+4)<2^w)
    (signed : width+1≤ w) (fit : digit<2^width) (val : SlotsAt a.mem base (bank+depth*width) width [digit])
    (off : bank+depth*width<2^w) (addr : base+(bank+depth*width)/w+1<2^w) :
    ∃ t,let z:=run Q ω a t
      z.pc=normalizedGuardExit e shortBody ((c+2)*levelBits σ m i≤ hashB σ m) digit ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j≠233 → (j < 408 ∨ 418≤ j) → z.mem j=a.mem j) ∧
      z.written⊆a.written∪Finset.range 418:=by
  obtain ⟨s,bs,bi,bo,bc,bf,bw⟩:=pattern_mode_run ω a pc site.mode positive arity bits pars.precision one room
  let b:=run Q ω a s
  have regs (j : ℕ) (hj : j<40) : b.mem j=a.mem j:=bf j (by omega) (by omega) (by omega)
  have parsB : PadParameters w (kCnt σ m) base bank width depth b:=by
    constructor <;> rw [regs _ (by decide)] <;> first
      | exact pars.start | exact pars.height | exact pars.radix | exact pars.ww
      | exact pars.area | exact pars.field | exact pars.precision
  have rootB : SlotsAt b.mem base (bank+depth*width) width [digit]:=by
    apply slots_same [digit] val
    intro j _
    have hi : 512≤ base+j/w:=safe.trans (Nat.le_add_right ..)
    rw [readBit,bf _ (by omega) (by omega) (by omega)];rfl
  have go {fresh active entry : ℕ} (atGuard : PatternRootAt Q entry fresh active) (atPc : b.pc=entry)
      (target : (if digit=0 then fresh else active)=normalizedGuardExit e shortBody ((c+2)*levelBits σ m i≤ hashB σ m) digit) :
    ∃ t,let z:=run Q ω a t
      z.pc=normalizedGuardExit e shortBody ((c+2)*levelBits σ m i≤ hashB σ m) digit ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j≠233 → (j < 408 ∨ 418≤ j) → z.mem j=a.mem j) ∧
      z.written⊆a.written∪Finset.range 418:=by
    obtain ⟨u,up,ui,uo,uc,uf,uw⟩:=pattern_root_guard_run ω b atGuard atPc parsB ((regs 8 (by decide)).trans one)
      safe signed fit rootB off addr
    let z:=run Q ω b u
    have all : run Q ω a (s+u)=z:=run_add ..
    refine ⟨s+u,?_⟩
    rw [all]
    refine ⟨up.trans target,ui.trans bi,uo.trans bo,uc.trans bc,fun j h k=>(uf j h k).trans (bf j h (by omega) (by omega)),?_⟩
    intro j hj
    rcases Finset.mem_union.mp (uw hj) with h|h
    · rcases Finset.mem_union.mp (bw h) with h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by have :=Finset.mem_range.mp h;omega))
    · exact Finset.mem_union_right _ h
  by_cases short : (c+2)*levelBits σ m i≤ hashB σ m
  · exact go site.shortGate (by simpa [short] using bs) (by simp [normalizedGuardExit,short])
  · exact go site.longGate (by simpa [short] using bs) (by simp [normalizedGuardExit,short])

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizedImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem normalized_counted_short {w cap bits c field width base start digit : ℕ} (a d : Config w)
    (seed old : Fin cap→Bool) (u v : Fin bits→Bool) (q : TriggerState c) (r t : Fin (c+2))
    (waits : List ℕ) (alpha : AlphaState) (done spare : Bool) (pos : 0< width) (fits : field≤ cap) :
    let head:=fun work=> counterRecordPrefix cap bits c seed work u v q r t
    let bytes:=fun work root pred=> head work++counterFields width (waits++[root])++List.ofFn (counterAlphaFlags pred done spare)
    let bank:=start+(head old).length
    let root:=bank+waits.length*width
    HeaderImage a base start (bytes old digit alpha) →
    (∀ j, readBit d.mem base j=
      if root≤ j ∧ j< root+width+3 then decide (j=root) else if start+cap≤ j ∧ j< start+cap+field then false else readBit a.mem base j) →
    HeaderImage d base start (bytes (shortBankImage old field 0) 1 none):=by
  intro head bytes bank root image mask
  let md:=List.ofFn u++(List.ofFn v++(counterField (Nat.clog 2 (2*(c+2))) (2*q.1.val+q.2.toNat)++
      (counterField (Nat.clog 2 (c+2)) r.val++counterField (Nat.clog 2 (c+2)) t.val)))
  let middle:=md++counterFields width waits
  have shape (work : Fin cap→Bool) (digit : ℕ) (pred : AlphaState) :
      bytes work digit pred=List.ofFn seed++(List.ofFn work++(middle++(counterField width digit++List.ofFn (counterAlphaFlags pred done spare)))):=by
    simp only [bytes,head,counterRecordPrefix,middle,md,counterFields,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  have off : root=start+cap+cap+middle.length:=by
    simp only [root,bank,head,counterRecordPrefix,middle,md,List.length_append,List.length_ofFn,counter_fields_length]
    omega
  rw [shape]
  apply short_group_start_image a d seed old middle alpha done spare fits pos (shape .. ▸ image)
  simpa only [←off] using mask

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupDecode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

theorem group_record_bank (start h bits c : ℕ) (seed work : Fin h→Bool) (u v : Fin bits→Bool)
    (q : TriggerState c) (s r : Fin (c+2)) :
    start+(counterRecordPrefix h bits c seed work u v q s r).length=start+2*h+2*bits+(3*Nat.clog 2 (c+2)+1):=by
  rw [counter_record_prefix_length,Nat.clog_of_two_le (by decide) (by omega : 2≤2*(c+2)),
    show (2*(c+2)+2-1)/2=c+2 by omega]
  omega

theorem GroupDecoded.short_image {σ m w n base start : ℕ} {seed : Seeds σ m} {L : Level}
    {xs : List Label} {pos : ℕ} {q : TriggerState L.c} {r : Fin (L.c+2)} {a : Config w} {bytes : List Bool}
    (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (short : (L.c+2)*levelBits σ m L.i≤ hashB σ m) (active : d.root≠0) :
    ∃ old,let g : ShortGroupTrace w σ m n L:=packedShortTrace seed L xs old q r d.done d.spare
      bytes=g.image pos := by
  obtain ⟨old,work⟩:=d.activeShort short active
  refine ⟨old,?_⟩
  dsimp only
  apply d.bytes.trans
  rw [groupRawImage,d.activeRoot active,work]
  simp only [groupRawFront,packedShortTrace,ShortGroupTrace.image,ShortGroupTrace.front,
    groupCounterState,List.map_take,List.append_assoc]

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenedGroup -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof GroupReader

set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

theorem GroupDecoded.opened_short {σ m w n base start : ℕ} {seed : Seeds σ m} {L : Level}
    {xs : List Label} {pos : ℕ} {q : TriggerState L.c} {r : Fin (L.c+2)} {a : Config w} {bytes : List Bool}
    (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (zero : d.root=0) (short : (L.c+2)*levelBits σ m L.i≤ hashB σ m) (z : Config w) :
    let width:=slotBits (kCnt σ m) n
    let key:=start+countHashBits σ m L.i L.c
    let root:=groupBankOffset σ m start L+Nat.clog 2 (L.c+2)*width
    (∀ j,readBit z.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root)
      else if key≤ j ∧ j< key+(L.c+2)*levelBits σ m L.i then false else readBit a.mem base j) →
    let g : ShortGroupTrace w σ m n L:=packedShortTrace seed L xs d.work q r d.done d.spare
    HeaderImage z base start (g.image pos):=by
  intro width key root mask g
  have empty:=d.first zero
  have values : ((xs.map (cntOf σ m)).take pos)=[]:=by rw [←List.map_take,empty];rfl
  let cap:=countHashBits σ m L.i L.c
  let len:=levelBits σ m L.i
  let dt:=Nat.clog 2 (L.c+2)
  let hseed:=counterRecordSeed (cap:=cap) (levelSeed seed L.i ((L.c+2)*len))
  let u:=fun j : Fin len=>(packedLabelWord w σ m L.i L.u).toNat.testBit j.val
  let v:=fun j : Fin len=>(packedLabelWord w σ m L.i L.v).toNat.testBit j.val
  let front:=fun work=> counterRecordPrefix cap len L.c hseed work u v q 0 r
  have raw:=d.image
  rw [d.bytes,groupRawImage] at raw
  simp only [empty,zero] at raw
  have bank : start+(front d.work).length=groupBankOffset σ m start L:=group_record_bank ..
  dsimp only [front] at bank
  have raw' : HeaderImage a base start (front d.work++counterFields width (List.replicate dt 0++[0])++List.ofFn (counterAlphaFlags none d.done d.spare)):=by
    simpa only [List.append_assoc,front,groupRawFront,cap,len,hseed,u,v,dt,width,groupCounterState,List.map_nil,List.foldl_nil,emptySlotStack] using raw
  have full:=normalized_counted_short a z hseed d.work u v q 0 r (List.replicate dt 0) none d.done d.spare
    (show 0< width from by simp [width,slotBits]) (short_bank_capacity (i:=L.i) short) raw' (by
      simpa only [List.length_replicate,bank] using mask)
  have hash0 : (BitVec.ofBoolListBE (keyOf σ m L.i (xs.take pos))).toNat=0:=by
    exact congrArg (fun ys : List Label=>(BitVec.ofBoolListBE (keyOf σ m L.i ys)).toNat) empty
  simpa only [g,packedShortTrace,ShortGroupTrace.image,ShortGroupTrace.front,empty,values,
    List.foldl_nil,emptySlotStack,pad_zero_digit,hash0] using full

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupReady -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader

theorem ShortGroupTrace.bank_offset {σ m n w : ℕ} {L : Level} (g : ShortGroupTrace w σ m n L) (start : ℕ) :
    g.bank start=groupBankOffset σ m start L:=group_record_bank ..

theorem TextParsedRow.short_args {w σ m base start : ℕ} {L : Level} {a : Config w} {child : BitVec w}
    {n : ℕ} (row : TextParsedRow σ m L.i L.c base start child a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) (fit : levelBits σ m L.i<2^w) :
    ShortBankArgs a σ m L.i L.c base start (levelBits σ m L.i) :=
  ⟨by rw [←row.address];simp,stack.ww,stack.area,stack.height,arity,row.scale,row.root,by rw [row.bits];simpa using Nat.mod_eq_of_lt fit⟩

theorem ShortGroupTrace.ready_from_scanner {σ m n w base start : ℕ} {L : Level} (g : ShortGroupTrace w σ m n L)
    (a : Config w) (pos : ℕ) (child : BitVec w) (img : HeaderImage a base start (g.image pos))
    (row : TextParsedRow σ m L.i L.c base start child a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) (fit : levelBits σ m L.i<2^w) : g.Ready base start pos a :=
  ⟨img,TextParsedRow.short_args row stack arity fit,by rwa [g.bank_offset],row.exponent,row.alphabet,row.indexCopy⟩

theorem GroupDecoded.short_ready {σ m w n base start : ℕ} {seed : Seeds σ m} {L : Level}
    {xs : List Label} {pos : ℕ} {q : TriggerState L.c} {r : Fin (L.c+2)} {a : Config w} {bytes : List Bool}
    (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (short : (L.c+2)*levelBits σ m L.i≤ hashB σ m) (active : d.root≠0)
    (child : BitVec w) (row : TextParsedRow σ m L.i L.c base start child a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) (fit : levelBits σ m L.i<2^w) :
    ∃ old,let g : ShortGroupTrace w σ m n L:=packedShortTrace seed L xs old q r d.done d.spare
      g.Ready base start pos a := by
  obtain ⟨old,eqn⟩:=d.short_image short active
  exact ⟨old,ShortGroupTrace.ready_from_scanner _ a pos child (eqn ▸ d.image) row stack arity fit⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenBounds -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem GroupOpenFrame.trans {w base start length : ℕ} {arena : Finset ℕ} {a b d : Config w}
    (f : GroupOpenFrame base start length arena a b) (g : GroupOpenFrame base start length arena b d) :
    GroupOpenFrame base start length arena a d :=
  ⟨g.input.trans f.input,g.output.trans f.output,g.coins.trans f.coins,
    g.space.trans (Finset.union_subset f.space Finset.subset_union_right),
    fun j h k l n=>(g.regs j h k l n).trans (f.regs j h k l n),fun j h=>(g.bits j h).trans (f.bits j h)⟩

theorem open_parsed_frame {w σ m i c base start : ℕ} {a b : Config w} {x : BitVec w}
    (row : TextParsedRow σ m i c base start x a.mem) (keep : ∀ j<48,b.mem j=a.mem j) :
    TextParsedRow σ m i c base start x b.mem:=by
  constructor <;> rw [keep _ (by decide)] <;> first
    | exact row.address | exact row.word | exact row.heap | exact row.unit | exact row.depth | exact row.count
    | exact row.index | exact row.prime | exact row.scale | exact row.root | exact row.bits | exact row.incoming
    | exact row.exponent | exact row.alphabet | exact row.indexCopy | exact row.radix

theorem open_stack_frame {w k base off width depth : ℕ} {a b : Config w}
    (pars : PadParameters w k base off width depth a) (keep : ∀ j<48,b.mem j=a.mem j) :
    PadParameters w k base off width depth b:=by
  constructor <;> rw [keep _ (by decide)] <;> first
    | exact pars.start | exact pars.height | exact pars.radix | exact pars.ww | exact pars.area | exact pars.field | exact pars.precision

theorem open_root_end {σ m n start : ℕ} (L : Level) :
    groupRootOffset σ m n start L+slotBits (kCnt σ m) n+3≤ start+countPayloadBits σ m n L.i L.c:=by
  simp only [groupRootOffset,groupBankOffset,countPayloadBits]
  rw [Nat.add_mul,Nat.clog_of_two_le (by decide) (by omega : 2≤2*(L.c+2)),show (2*(L.c+2)+2-1)/2=L.c+2 by omega]
  omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenShort -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem open_short_entry {w σ m n base start e pos : ℕ} {seed : Seeds σ m} {L : Level} {xs : List Label}
    {q : TriggerState L.c} {r : Fin (L.c+2)} {Q : Program} {bytes : List Bool} {a : Config w} {arena : Finset ℕ}
    (ω : ℕ→BitVec w) (x : Label) (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (short : (L.c+2)*levelBits σ m L.i≤ hashB σ m) (geometry : GroupOpenBounds w σ m n base start L arena)
    (pc : a.pc=(if d.root=0 then e else e+172)) (site : PatternProtectAt Q e shortGroupStart)
    (row : TextParsedRow σ m L.i L.c base start (packedLabelWord w σ m L.i x) a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) :
    ∃ b : Config w,Reach Q ω a b ∧ b.pc=e+172 ∧ GroupOpenFrame base start (countPayloadBits σ m n L.i L.c) arena a b ∧
      ∃ old,(packedShortTrace (w:=w) (n:=n) seed L xs old q r d.done d.spare).Ready base start pos b:=by
  by_cases zero : d.root=0
  · let width:=slotBits (kCnt σ m) n
    let cap:=countHashBits σ m L.i L.c
    let bank:=groupBankOffset σ m start L
    let root:=groupRootOffset σ m n start L
    have sep : start+2*cap≤ bank:=by dsimp [bank,cap,groupBankOffset];omega
    obtain ⟨u,loc,mask,inp,out,coin,regs,used⟩:=normalize_short_row ω a (by simpa [zero] using pc) site
      (TextParsedRow.short_args row stack arity geometry.labelFit) stack.field stack.start geometry.baseSafe short geometry.hashFit geometry.tailFit
      sep geometry.high geometry.addr
    let b:=run Q ω a u
    have small (j : ℕ) (hj : j<48) : b.mem j=a.mem j:=regs j (by have :=geometry.baseSafe;omega) (by omega)
    have actual:=d.opened_short zero short b mask
    have ready:=ShortGroupTrace.ready_from_scanner (packedShortTrace seed L xs d.work q r d.done d.spare) b pos _
      actual (open_parsed_frame row small) (open_stack_frame stack small) ((congrArg BitVec.toNat (small 33 (by decide))).trans arity) geometry.labelFit
    refine ⟨b,⟨u,rfl⟩,loc,⟨inp,out,coin,?_,fun j _ hb _ ha=> regs j ha hb,?_⟩,d.work,ready⟩
    · apply used.trans (Finset.union_subset_union_right _)
      apply Finset.union_subset geometry.low
      apply Finset.union_subset geometry.keyCells
      exact Finset.union_subset geometry.rootCells ((by decide : ({41,42}:Finset ℕ)⊆Finset.range 456).trans geometry.low)
    · intro j outside
      have ends:=open_root_end (σ:=σ) (m:=m) (n:=n) (start:=start) L
      have bound:=(short_bank_capacity (i:=L.i) short)
      have bottom : bank≤ root:=Nat.le_add_right .. 
      change groupRootOffset σ m n start L+width+3≤ _ at ends
      change _≤ cap at bound
      change root+width+3≤ _ at ends
      change readBit b.mem base j=readBit a.mem base j
      rw [mask]
      change (if root≤ j ∧ j< root+width+3 then decide (j=root) else if start+cap≤ j ∧ j< start+cap+_ then false else _)=_
      rw [if_neg (by omega),if_neg (by omega)]
  · obtain ⟨old,ready⟩:=d.short_ready short zero _ row stack arity geometry.labelFit
    exact ⟨a,Reach.refl ..,by simpa [zero] using pc,⟨rfl,rfl,rfl,Finset.subset_union_left,fun _ _ _ _ _=> rfl,fun _ _=> rfl⟩,old,ready⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenDispatch -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

theorem normalized_open_group {w σ m n base start e pos : ℕ} {seed : Seeds σ m} {L : Level} {xs : List Label}
    {q : TriggerState L.c} {r : Fin (L.c+2)} {Q : Program} {bytes : List Bool} {a : Config w} {arena : Finset ℕ}
    {shortBody longBody : ℕ→Program}
    (ω : ℕ→BitVec w) (x : Label) (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (geometry : GroupOpenBounds w σ m n base start L arena) (pc : a.pc=e) (site : PatternNormalizedAt Q e shortBody longBody)
    (row : TextParsedRow σ m L.i L.c base start (packedLabelWord w σ m L.i x) a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) :
    ∃ z : Config w, Reach Q ω a z ∧ GroupOpenFrame base start (countPayloadBits σ m n L.i L.c) arena a z ∧
      (((L.c+2)*levelBits σ m L.i≤ hashB σ m ∧ z.pc=normalizedShortEntry e ∧
        ∃ old,(packedShortTrace (w:=w) (n:=n) seed L xs old q r d.done d.spare).Ready base start pos z) ∨
      (hashB σ m<(L.c+2)*levelBits σ m L.i ∧ z.pc=normalizedLongEntry e shortBody ∧
        (packedLongTrace (w:=w) (n:=n) seed L xs q r d.done d.spare).Ready base start pos z)):=by
  have width : (a.mem 36).toNat=levelBits σ m L.i:=by rw [row.bits];simpa using Nat.mod_eq_of_lt geometry.labelFit
  obtain ⟨u,gate,inp,out,coins,regs,space⟩:=pattern_normalized_gate ω a pc site stack row.unit
    geometry.positive arity width geometry.baseSafe geometry.keyFit (by have :=geometry.tailFit;omega) d.fits d.digit
    geometry.high geometry.addr
  let b:=run Q ω a u
  have small (j : ℕ) (hj : j<48) : b.mem j=a.mem j:=regs j (by omega) (by omega)
  have heap (j : ℕ) : readBit b.mem base j=readBit a.mem base j:=by
    have high : 512≤ base+j/w:=geometry.baseSafe.trans (Nat.le_add_right ..)
    rw [readBit,regs _ (by omega) (by omega)];rfl
  let dec:=d.at_gate heap
  have frame : GroupOpenFrame base start (countPayloadBits σ m n L.i L.c) arena a b:=
    ⟨inp,out,coins,space.trans (Finset.union_subset_union_right ((Finset.range_mono (by decide : 418≤456)).trans geometry.low)),
      fun j h k _ _=> regs j h (by omega),fun j _=> heap j⟩
  have runB : Reach Q ω a b:=⟨u,rfl⟩
  have rowB:=open_parsed_frame row small
  have stackB:=open_stack_frame stack small
  have arityB:=(congrArg BitVec.toNat (small 33 (by decide))).trans arity
  by_cases short : (L.c+2)*levelBits σ m L.i≤ hashB σ m
  · have atB : b.pc=(if dec.root=0 then e+53 else e+53+172):=by
      simpa only [dec,GroupDecoded.at_gate,normalizedGuardExit,if_pos short,normalizedShortEntry] using gate
    obtain ⟨z,reach,final,fr,ready⟩:=open_short_entry ω x dec short geometry atB site.shortInit rowB stackB arityB
    exact ⟨z,runB.trans reach,frame.trans fr,Or.inl ⟨short,final,ready⟩⟩
  · have long : hashB σ m<(L.c+2)*levelBits σ m L.i:=Nat.lt_of_not_ge short
    have atB : b.pc=(if dec.root=0 then normalizedLongGate e shortBody+45 else normalizedLongGate e shortBody+45+442):=by
      simpa only [dec,GroupDecoded.at_gate,normalizedGuardExit,if_neg short,normalizedLongEntry] using gate
    obtain ⟨z,reach,final,fr,ready⟩:=open_long_entry ω x dec long geometry atB site.longInit rowB stackB arityB
    exact ⟨z,runB.trans reach,frame.trans fr,Or.inr ⟨long,final,ready⟩⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader

theorem solution {w σ m n base start e pos : ℕ} {seed : Seeds σ m} {L : Level} {xs : List Label}
    {q : TriggerState L.c} {r : Fin (L.c+2)} {Q : Program} {bytes : List Bool} {a : Config w} {arena : Finset ℕ}
    {shortBody longBody : ℕ→Program}
    (ω : ℕ→BitVec w) (x : Label) (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (geometry : GroupOpenBounds w σ m n base start L arena) (pc : a.pc=e) (site : PatternNormalizedAt Q e shortBody longBody)
    (row : TextParsedRow σ m L.i L.c base start (packedLabelWord w σ m L.i x) a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) :
    ∃ z : Config w, Reach Q ω a z ∧ GroupOpenFrame base start (countPayloadBits σ m n L.i L.c) arena a z ∧
      (((L.c+2)*levelBits σ m L.i≤ hashB σ m ∧ z.pc=normalizedShortEntry e ∧
        ∃ old,(packedShortTrace (w:=w) (n:=n) seed L xs old q r d.done d.spare).Ready base start pos z) ∨
      (hashB σ m<(L.c+2)*levelBits σ m L.i ∧ z.pc=normalizedLongEntry e shortBody ∧
        (packedLongTrace (w:=w) (n:=n) seed L xs q r d.done d.spare).Ready base start pos z)) :=
  @ExactPatternStream.ImplementationProof.normalized_open_group w σ m n base start e pos seed L xs q r Q bytes a arena shortBody longBody ω x d geometry pc site row stack arity
