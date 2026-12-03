-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.first_digest_run
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:37:46.269428+00:00
-- url     : https://prove2.me/submissions/d59a8add-7097-4ba5-be7b-214a9ca5de3e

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
import Theorems.hex_49.hex_83.Thm_ExactPatternStream_HashProof_first_learned_from_scan_masked

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

end ExactPatternStream.MachineProof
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

/- Stage.PackedRecordArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem header_zero_test {w : Nat} (hw : 0< w) (x : BitVec w) (small : 2*x.toNat<2^w) :
    (x-1).msb=decide (x.toNat=0) := by
  by_cases zero : x.toNat=0
  · have eq : x=0 := BitVec.eq_of_toNat_eq (by simpa using zero)
    simp [eq,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · rw [decide_eq_false zero]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    have nowrap : ¬ BitVec.usubOverflow x 1 := by
      simp [BitVec.usubOverflow,BitVec.toNat_one hw]
      omega
    rw [BitVec.toNat_sub_of_not_usubOverflow nowrap]
    change 2*(x.toNat-(1#w).toNat)<2^w
    rw [BitVec.toNat_one hw]
    omega

end ExactPatternStream.PackedRAM
end

/- Stage.CounterRecordSlotFields -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks PackedRAM ImplementationProof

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

/- Stage.PackedArena -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem packed_area_interval {base bits w a : ℕ} :
    a∈packedArea base bits w ↔ base≤ a ∧ a< base+(bits+w-1)/w := by
  constructor
  · intro mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have pos := Finset.mem_range.mp hj
    omega
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨a-base,Finset.mem_range.mpr (by omega),?_⟩
    omega

theorem record_guard_write {base bits w offset : ℕ} (pos : 0< w) (within : offset≤ bits) :
    base+offset/w ∈ guardedRecordArea base bits w ∧
    base+offset/w+1 ∈ guardedRecordArea base bits w := by
  have cmp : offset/w ≤ (bits+w-1)/w := Nat.div_le_div_right (by omega)
  have words : (bits+2*w+w-1)/w = (bits+w-1)/w+2 := by
    rw [show bits+2*w+w-1=(bits+w-1)+2*w by omega,Nat.add_mul_div_right _ _ pos]
  have first : base ≤ base+offset/w := Nat.le_add_right _ _
  constructor
  · exact packed_area_interval.mpr ⟨first,by rw [words]; omega⟩
  · exact packed_area_interval.mpr ⟨first.trans (Nat.le_succ _),by rw [words]; omega⟩

end ExactPatternStream.PackedRAM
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

/- Stage.ProjectionJobHead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_dispatch_cells {w base origin d q i : ℕ} (level : i≤ d) :
    jobSearchCells ∪ insert 16 (putFieldCells base (origin+i*(4*q+2)) w) ⊆
      jobKernelCells w base origin d q := by
  have lo : origin/w≤(origin+i*(4*q+2))/w := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hi : (origin+i*(4*q+2))/w≤(origin+d*(4*q+2))/w :=
    Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ level) _)
  intro j hj
  change j∈Finset.range 38 ∪ Finset.Icc _ _
  simp only [putFieldCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hj
  rcases hj with small|rfl|small|rfl|rfl
  · exact Finset.mem_union_left _ ((by decide : jobSearchCells⊆Finset.range 38) small)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)

end ExactPatternStream.HashProof
end

/- Stage.StackLabelDecode -/
section
namespace ExactPatternStream.MachineProof
open SoundProof DynBrooks

theorem label_append_value (xs ys : List Bool) :
    (BitVec.ofBoolListBE (xs++ys)).toNat =
      (BitVec.ofBoolListBE xs).toNat * 2^ys.length + (BitVec.ofBoolListBE ys).toNat := by
  induction xs with
  | nil => simp [BitVec.ofBoolListBE]
  | cons x xs ih =>
    simp only [List.cons_append,BitVec.ofBoolListBE,BitVec.toNat_cons',Nat.shiftLeft_eq,
      List.length_append,Nat.pow_add,Nat.add_mul,ih,Nat.mul_assoc,Nat.add_assoc]

theorem label_zero_suffix (d : ℕ) :
    (BitVec.ofBoolListBE (List.replicate d false)).toNat=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ,BitVec.ofBoolListBE,BitVec.toNat_cons',ih]

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionGroupStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem group_start_cells (w base jobs frames d q : ℕ) :
    groupStartCells w base jobs frames d q ⊆
      insert 50 (insert 51 (SeedCells w base jobs frames d q)) := by
  let offset:=frames+d*(4*q+2)
  let region:=SeedCells w base jobs frames d q
  have old : region⊆insert 50 (insert 51 region) := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have small : Finset.range 38⊆region := Finset.subset_union_left.trans Finset.subset_union_left
  have kept : regCells emptyParserOps⊆insert 50 (insert 51 region) := by
    intro j hj
    simp only [emptyParserOps,regCells,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
      Finset.mem_insert,Finset.notMem_empty,or_false] at hj ⊢
    rcases hj with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have reg : regCells pauseLabelArgs⊆Finset.range 38 := by decide
  have put : putFieldCells base offset w⊆jobKernelCells w base frames d q := by
    intro j hj
    have h:=job_dispatch_cells (w:=w) (base:=base) (origin:=frames) (d:=d) (q:=q) (i:=d) le_rfl
    exact h (Finset.mem_union_right _ (Finset.mem_insert_of_mem hj))
  have pause : pauseLabelCells base offset w⊆region := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|inside
    · exact small (by decide)
    rcases Finset.mem_union.mp inside with low|store
    · exact small (reg low)
    · exact Finset.mem_union_right _ (put store)
  exact Finset.union_subset (Finset.union_subset old kept) (pause.trans old)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCountedGroup -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

theorem counted_group_footprints (w b base jobs frames d : ℕ) :
    groupStartCells w base jobs frames d (hashQ b)⊆countedGroupCells w b base jobs frames d ∧
    projectionGroupCells w b base jobs frames d⊆countedGroupCells w b base jobs frames d := by
  let q:=hashQ b
  let U:=countedGroupCells w b base jobs frames d
  have low : Finset.range 60 ⊆ U := Finset.subset_union_left
  have seed : SeedCells w base jobs frames d q ⊆ U := Finset.subset_union_right
  have begin : groupStartCells w base jobs frames d q ⊆ U := by
    intro j hj
    have mem:=group_start_cells w base jobs frames d q hj
    rw [Finset.mem_insert,Finset.mem_insert] at mem
    rcases mem with rfl|rfl|old
    · exact low (by decide)
    · exact low (by decide)
    · exact seed old
  have parser : projectionParserCells w base jobs frames d q⊆U :=
    Finset.union_subset ((by decide : projectionBitCells⊆Finset.range 60).trans low) seed
  have word : projectionWordCells ⊆ U := (by decide : projectionWordCells⊆Finset.range 60).trans low
  have resume : resumeLabelCells ⊆ U := (by decide : resumeLabelCells⊆Finset.range 60).trans low
  have pause : pauseLabelCells base (frames+d*(4*q+2)) w ⊆ U := Finset.subset_union_right.trans begin
  have cont : projectionContinueCells w b base jobs frames d⊆U :=
    Finset.union_subset (Finset.union_subset resume (Finset.union_subset word parser)) pause
  have done : projectionEndCells w b base jobs frames d⊆U :=
    Finset.union_subset resume (Finset.insert_subset_iff.mpr ⟨low (by decide),
      Finset.insert_subset_iff.mpr ⟨low (by decide),Finset.union_subset word parser⟩⟩)
  exact ⟨begin,Finset.union_subset (Finset.union_subset ((by decide : ({37,58,59} : Finset ℕ)⊆Finset.range 60).trans low) cont) done⟩

end ExactPatternStream.HashProof
end

/- Stage.FirstHashOperands -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

attribute [local irreducible] DynBrooks.run

theorem first_hash_operands {Q : Program} {w σ m j base : ℕ} {u v : Label}
    (ω : ℕ→BitVec w) (c : Config w) (site : ∀ i<15,Q[c.pc+i]?=firstHashLoad[i]?.map Assignment.instr)
    (dec : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) c u v)
    (hashWidth : (c.mem 141).toNat=hashB σ m) (labelWidth : (c.mem 142).toNat=levelBits σ m 0)
    (room : (j+2)*levelBits σ m 0<2^w) :
    let z:=run Q ω c 15
    z.pc=c.pc+15 ∧ HashWidths z σ m j ∧ DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) z u v ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ i, i∉regCells firstHashLoad → z.mem i=c.mem i) ∧
    z.written⊆c.written∪Finset.range 60 := by
  intro z
  obtain ⟨pc,mem,inp,out,coin,foot⟩ := reg_circuit Q ω firstHashLoad c site
  change z.mem=regEval firstHashLoad c.mem at mem
  have keep (i : ℕ) (hi : i∉regCells firstHashLoad) : z.mem i=c.mem i := by
    rw [mem];exact regEval_preserves _ _ _ hi
  have cast (i : ℕ) {x : ℕ} (h : (c.mem i).toNat=x) : c.mem i=BitVec.ofNat w x := by
    rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have rootWord : z.mem 35=BitVec.ofNat w (bigL σ m) := by
    rw [mem]
    change ((1+1)*(1+1)+(1+1)*(1+1))*c.mem 75=_
    rw [cast 75 dec.sizeLog,show (1:BitVec w)=BitVec.ofNat w 1 from rfl]
    simp only [←BitVec.ofNat_add,←BitVec.ofNat_mul,bigL]
  have scaleWord : z.mem 34=BitVec.ofNat w (340*hashB σ m) := by
    rw [mem]
    let four : BitVec w := (1+1)*(1+1)
    change (((four*four+1)*(four+1))*four)*(c.mem 141 ||| c.mem 141)=_
    rw [BitVec.or_self,cast 141 hashWidth]
    simp only [four,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  have keyWord : (z.mem 46).toNat=(j+2)*levelBits σ m 0 := by
    rw [mem]
    change ((c.mem 43+(1+1))*(c.mem 142 ||| c.mem 142)).toNat=_
    rw [BitVec.or_self,cast 43 dec.runCount,cast 142 labelWidth,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,
      ←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt room]
  have bword : z.mem 45=c.mem 141 := by rw [mem];exact BitVec.or_self
  have label : z.mem 36=c.mem 142 := by rw [mem];exact BitVec.or_self
  have still : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) z u v := by
    obtain ⟨h1,h2,h3,h10,h12,h32,h37,h39,h42,h43,h75,h258⟩ := dec
    constructor <;> simp only [keep 1 (by decide),keep 2 (by decide),keep 3 (by decide),keep 10 (by decide),
      keep 12 (by decide),keep 32 (by decide),keep 37 (by decide),keep 39 (by decide),keep 42 (by decide),
      keep 43 (by decide),keep 75 (by decide),keep 258 (by decide)] <;> assumption
  have small : regCells firstHashLoad⊆Finset.range 60 := by decide
  change z.written=c.written∪regCells firstHashLoad at foot
  exact ⟨pc,⟨(congrArg BitVec.toNat bword).trans hashWidth,(congrArg BitVec.toNat label).trans labelWidth,
    keyWord,scaleWord,rootWord⟩,still,inp,out,coin,keep,foot ▸ Finset.union_subset_union_right small⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstShortGroupValue -/
section
namespace ExactPatternStream.HashProof
open MachineProof SoundProof

private theorem lemma92FirstShortGroupValue_repunit_identity {B : ℕ} (hB : 1 < B) (n : ℕ) :
    (B-1)*lemma92FirstShortGroupValue_repunit B n+1 = B^n := by
  induction n with
  | zero => simp [lemma92FirstShortGroupValue_repunit]
  | succ n ih =>
    rw [lemma92FirstShortGroupValue_repunit,pow_succ,← ih]
    have h : B-1+1=B := by omega
    calc
      (B-1)*(lemma92FirstShortGroupValue_repunit B n*B+1)+1 = ((B-1)*lemma92FirstShortGroupValue_repunit B n)*B+(B-1+1) := by
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.add_assoc]
      _ = ((B-1)*lemma92FirstShortGroupValue_repunit B n+1)*B := by rw [h,Nat.add_mul,Nat.one_mul]

private theorem lemma92FirstShortGroupValue_bits_append (xs ys : List Bool) :
    lemma92FirstShortGroupValue_bitsValue (xs++ys)=lemma92FirstShortGroupValue_bitsValue xs*2^ys.length+lemma92FirstShortGroupValue_bitsValue ys :=
  label_append_value xs ys

private theorem lemma92FirstShortGroupValue_repeated_code_value (f : Label → List Bool) (u : Label) (n : ℕ) :
    lemma92FirstShortGroupValue_bitsValue ((List.replicate n u).flatMap f) =
      lemma92FirstShortGroupValue_bitsValue (f u)*lemma92FirstShortGroupValue_repunit (2^(f u).length) n := by
  induction n with
  | zero => change 0=_; simp [lemma92FirstShortGroupValue_repunit]
  | succ n ih =>
    rw [List.replicate_succ',List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [lemma92FirstShortGroupValue_bits_append,ih,lemma92FirstShortGroupValue_repunit,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]

theorem first_group_value {σ m i : ℕ} (h u v : Label) (c : ℕ)
    (hu : Coded σ m i u) (hv : Coded σ m i v) (pos : 0 < levelBits σ m i) :
    let k := levelBits σ m i
    let value := fun x => (BitVec.ofBoolListBE (codeLabel σ m i x)).toNat
    (BitVec.ofBoolListBE (keyOf σ m i (([h]++List.replicate c u)++[v]))).toNat =
      (value h*2^(c*k) + value u*((2^(c*k)-1)/(2^k-1)))*2^k+value v := by
  let f := codeLabel σ m i
  let k := levelBits σ m i
  have wu : (f u).length=k := code_width hu
  have wv : (f v).length=k := code_width hv
  have rc : ((List.replicate c u).flatMap f).length=c*k := by
    induction c with
    | zero => simp
    | succ c ih => simp only [List.replicate_succ,List.flatMap_cons,List.length_append,wu,ih,
                    Nat.succ_mul,Nat.add_comm]
  have powers : 2^(c*k)=(2^k)^c := by rw [Nat.mul_comm c k,pow_mul]
  have hB : 1 < 2^k := Nat.one_lt_two_pow (by omega)
  have ident := lemma92FirstShortGroupValue_repunit_identity hB c
  have quotient : (2^(c*k)-1)/(2^k-1) = lemma92FirstShortGroupValue_repunit (2^k) c := by
    rw [powers]
    exact Nat.div_eq_of_eq_mul_right (by omega) (by omega)
  change lemma92FirstShortGroupValue_bitsValue ((([h]++List.replicate c u)++[v]).flatMap f)=
    (lemma92FirstShortGroupValue_bitsValue (f h)*2^(c*k)+lemma92FirstShortGroupValue_bitsValue (f u)*((2^(c*k)-1)/(2^k-1)))*2^k+lemma92FirstShortGroupValue_bitsValue (f v)
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,lemma92FirstShortGroupValue_bits_append,
    wv,rc,lemma92FirstShortGroupValue_repeated_code_value,wu,quotient]

theorem first_short_group_value {σ m i L b : ℕ} (s : HSeed L b) (h u v : Label) (c : ℕ)
    (hu : Coded σ m i u) (hv : Coded σ m i v) (pos : 0 < levelBits σ m i) (short : L ≤ b) :
    let k := levelBits σ m i
    let value := fun x => (BitVec.ofBoolListBE (codeLabel σ m i x)).toNat
    (BitVec.ofBoolListBE (hashEval L b s (keyOf σ m i (([h]++List.replicate c u)++[v])))).toNat =
      ((value h*2^(c*k) + value u*((2^(c*k)-1)/(2^k-1)))*2^k+value v)*2^(b-L) := by
  rw [show hashEval L b s (keyOf σ m i (([h]++List.replicate c u)++[v]))=
      keyOf σ m i (([h]++List.replicate c u)++[v])++List.replicate (b-L) false by
      simp [hashEval,short],label_append_value,label_zero_suffix,List.length_replicate,Nat.add_zero,
      first_group_value h u v c hu hv pos]

end ExactPatternStream.HashProof
end

/- Stage.FirstShortGroupWord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof

attribute [local irreducible] DynBrooks.run

private theorem lemma92FirstShortGroupWord_nat_word_shift {w : ℕ} (x s : ℕ) :
    BitVec.ofNat w x <<< s = BitVec.ofNat w (x*2^s) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]

private theorem lemma92FirstShortGroupWord_short_word_algebra {w b k n : ℕ} (x y z : ℕ)
    (pos : 0 < k) (short : (n+2)*k ≤ b) (room : b ≤ w) :
    let wv := BitVec.ofNat w
    let j := wv n*wv k
    let den := ((1 : BitVec w) <<< (wv k).toNat)-1
    let num := ((1 : BitVec w) <<< j.toNat)-1
    let f := num/den
    let acc := ((((wv x <<< j.toNat)+wv y*f) <<< (wv k).toNat)+wv z)
    acc <<< (wv b-(j+wv k+wv k)).toNat =
      wv (((x*2^(n*k)+y*((2^(n*k)-1)/(2^k-1)))*2^k+z)*2^(b-(n+2)*k)) := by
  let wv := BitVec.ofNat w
  have L : (n+2)*k = n*k+k+k := by rw [Nat.add_mul,Nat.two_mul,Nat.add_assoc]
  have fexp : w < 2^w := Nat.lt_two_pow_self
  have nk : n*k < w := by omega
  have kw : k < w := by omega
  have wpos : 0 < w := by omega
  have one : (1 : BitVec w).toNat=1 := BitVec.toNat_one wpos
  have fit (a : ℕ) (ha : a ≤ w) : (wv a).toNat=a := Nat.mod_eq_of_lt (by omega)
  have j : (wv n*wv k) = wv (n*k) := (BitVec.ofNat_mul n k).symm
  have powerMinus (s : ℕ) (hs : s < w) :
      (((1 : BitVec w) <<< s)-1).toNat=2^s-1 := by
    have e : ((1 : BitVec w) <<< s).toNat = 2^s := by
      rw [BitVec.toNat_shiftLeft,one,Nat.shiftLeft_eq,Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)]
    have le : (1 : BitVec w) ≤ ((1 : BitVec w) <<< s) := by
      rw [BitVec.le_def,one,e]
      exact Nat.two_pow_pos _
    rw [BitVec.toNat_sub_of_le le,e,one]
  have frac : (((1 : BitVec w) <<< (n*k))-1)/(((1 : BitVec w) <<< k)-1) =
      wv ((2^(n*k)-1)/(2^k-1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv,powerMinus _ nk,powerMinus _ kw]
    change _ = _ % 2^w
    apply (Nat.mod_eq_of_lt _).symm
    exact lt_of_le_of_lt (Nat.div_le_self ..) (lt_of_le_of_lt (Nat.sub_le ..)
      (Nat.pow_lt_pow_right (by decide) nk))
  have pad : (wv b-(wv (n*k)+wv k+wv k)).toNat = b-(n+2)*k := by
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←L,BitVec.ofNat_sub_ofNat_of_le b _ (by omega) short,
      fit _ (by omega)]
  dsimp only
  rw [j,fit _ (by omega : n*k ≤ w),fit _ (by omega : k ≤ w),frac,pad,lemma92FirstShortGroupWord_nat_word_shift,
    ←BitVec.ofNat_mul,←BitVec.ofNat_add,lemma92FirstShortGroupWord_nat_word_shift,←BitVec.ofNat_add,lemma92FirstShortGroupWord_nat_word_shift]

theorem first_short_group_word {w σ m i n b : ℕ} {Q : Program}
    (ω : ℕ → BitVec w) (a : Config w) (h u v : Label)
    (s : HSeed ((n+2)*levelBits σ m i) b)
    (hu : Coded σ m i u) (hv : Coded σ m i v) (pos : 0 < levelBits σ m i)
    (short : (n+2)*levelBits σ m i ≤ b) (room : b ≤ w)
    (site : ∀ j<16,Q[a.pc+j]?=(firstShortGroupOps[j]?).map Assignment.instr)
    (head : a.mem 6=packedLabelWord w σ m i h)
    (middle : a.mem 1=packedLabelWord w σ m i u)
    (tail : a.mem 0=packedLabelWord w σ m i v)
    (count : a.mem 2=BitVec.ofNat w n) (kreg : a.mem 46=BitVec.ofNat w (levelBits σ m i))
    (breg : a.mem 45=BitVec.ofNat w b) :
    let d := run Q ω a 16
    d.pc=a.pc+16 ∧ d.mem 41=
      (BitVec.ofBoolListBE (hashEval _ b s (keyOf σ m i (([h]++List.replicate n u)++[v])))).setWidth w ∧
    d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
    (∀ j ∉ ({41,37,39,40,59} : Finset ℕ),d.mem j=a.mem j) ∧
    d.written=a.written∪{41,37,39,40,59} := by
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω firstShortGroupOps a site
  let d := run Q ω a 16
  change d.mem=regEval firstShortGroupOps a.mem at mem
  refine ⟨pc,?_,inp,out,coin,?_,?_⟩
  · change d.mem 41=_
    let value := fun x => (BitVec.ofBoolListBE (codeLabel σ m i x)).toNat
    have packed (x : Label) : packedLabelWord w σ m i x=BitVec.ofNat w (value x) :=
      (BitVec.ofNat_toNat ..).symm
    rw [mem,←BitVec.ofNat_toNat,first_short_group_value s h u v n hu hv pos short]
    simpa [firstShortGroupOps,regEval,Assignment.apply,RegOp.eval,head,middle,tail,count,kreg,breg,
      packed,value] using lemma92FirstShortGroupWord_short_word_algebra (value h) (value u) (value v) pos short room
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [firstShortGroupOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · apply writes.trans
    apply congrArg (a.written ∪ ·)
    decide

end ExactPatternStream.HashProof
end

/- Stage.FirstShortGroupProbe -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

attribute [local irreducible] DynBrooks.run

theorem first_short_group_probe_digest {w σ m n : ℕ} {Q : Program}
    (ω : ℕ → BitVec w) (a : Config w) (h u v : Label)
    (s : HSeed ((n+2)*levelBits σ m 0) (hashB σ m))
    (hh : Coded σ m 0 h) (hu : Coded σ m 0 u) (hv : Coded σ m 0 v)
    (short : (n+2)*levelBits σ m 0 ≤ hashB σ m) (room : hashB σ m ≤ w)
    (site : ∀ j<16,Q[a.pc+j]?=(firstShortGroupOps[j]?).map Assignment.instr)
    (head : a.mem 6=packedLabelWord w σ m 0 h)
    (middle : a.mem 1=packedLabelWord w σ m 0 u)
    (tail : a.mem 0=packedLabelWord w σ m 0 v) (count : a.mem 2=BitVec.ofNat w n)
    (bits : (a.mem 46).toNat=levelBits σ m 0) (hashBits : (a.mem 45).toNat=hashB σ m) :
    let key := keyOf σ m 0 (h::(List.replicate n u++[v]))
    let d := run Q ω a 16
    d.pc=a.pc+16 ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (hashEval _ _ s key)).toNat ∧
    d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
    (∀ j ∉ ({41,37,39,40,59} : Finset ℕ),d.mem j=a.mem j) ∧
    ∀ j≤16,(run Q ω a j).written⊆a.written∪{41,37,39,40,59} := by
  let k := levelBits σ m 0
  let f := codeLabel σ m 0
  let key := keyOf σ m 0 (h::(List.replicate n u++[v]))
  have pos : 0 < k := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < σ+2)
  have fw : (f u).length=k := code_width hu
  have rep (t : ℕ) : ((List.replicate t u).flatMap f).length=t*k := by
    induction t with
    | zero => simp
    | succ t ih => simp only [List.replicate_succ,List.flatMap_cons,List.length_append,fw,ih,Nat.succ_mul,Nat.add_comm]
  have keyLen : key.length=(n+2)*k := by
    change ((h::(List.replicate n u++[v])).flatMap f).length=_
    simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.length_append,
      show (f h).length=k from code_width hh,show (f v).length=k from code_width hv,rep,Nat.add_mul,Nat.two_mul]
    omega
  have len : key.length = (n+2)*levelBits σ m 0 := keyLen
  have fits : (hashEval _ (hashB σ m) s key).length ≤ w := by
    simp only [hashEval,if_pos short,List.length_append,List.length_replicate,len]
    omega
  have view (j : ℕ) : a.mem j=BitVec.ofNat w (a.mem j).toNat := by
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨pc,digest,inp,out,coin,keep,wr⟩ := first_short_group_word ω a h u v s hu hv pos short room
    site head middle tail count ((view 46).trans (congrArg _ bits)) ((view 45).trans (congrArg _ hashBits))
  refine ⟨pc,?_,inp,out,coin,keep,?_⟩
  · rw [digest]
    exact BitVec.toNat_setWidth_of_le fits
  · intro j hj
    exact (run_written_mono Q ω a hj).trans wr.le

end ExactPatternStream.HashProof
end

/- Stage.HashReturnSelect -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92HashReturnSelect_hash_selector_range {w b L : ℕ} (minB : 4≤ b) (fits : b≤ w) (key : L<2^w) :
    b+1<2^w ∧ 2*(L/(b+1))<2^w := by
  constructor
  · have w2 : 2≤ w := by omega
    obtain ⟨n,eqn⟩ := Nat.exists_eq_add_of_le w2
    have p := Nat.lt_two_pow_self (n:=n)
    rw [eqn,Nat.pow_add]
    omega
  · calc
      2*(L/(b+1)) = (L/(b+1))*2 := Nat.mul_comm .. 
      _ ≤ (L/(b+1))*(b+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ L := Nat.div_mul_le_self .. 
      _ < 2^w := key

theorem select_hash_return {Q : Program} {w L b entry shortDest longDest : ℕ}
    (tape : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (site : ∀ j<11,Q[entry+j]?=(hashReturnSelectCode entry shortDest longDest)[j]?)
    (len : (c.mem 46).toNat=L) (bits : (c.mem 45).toNat=b) (ordinary : 4≤ b) (fit : b≤ w) :
    let clocks := if L≤ b then 7 else 9
    let d := run Q tape c clocks
    d.pc=(if L≤ b then shortDest else longDest) ∧
    (L≤ b → (d.mem 5).toNat=b-L) ∧ (b< L → (d.mem 4).toNat=hashQ b ∧ (d.mem 5).toNat=b-2*hashQ b) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉hashSelectCells,d.mem j=c.mem j) ∧
    ∀ s≤ clocks,(run Q tape c s).written ⊆ c.written∪hashSelectCells := by
  let a := run Q tape c 4
  have key : L<2^w := len ▸ (c.mem 46).isLt
  obtain ⟨bFits,qFits⟩ := lemma92HashReturnSelect_hash_selector_range ordinary fit key
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have head (j : ℕ) (hj : j<4) : Q[c.pc+j]?=hashSizeTest[j]?.map Assignment.instr := by
    rw [pc]
    interval_cases j <;> exact site _ (by decide)
  obtain ⟨at4,mem4,in4,out4,coin4,used4⟩ := reg_circuit Q tape hashSizeTest c head
  change a.mem=regEval hashSizeTest c.mem at mem4
  have p4 : a.pc=entry+4 := (show a.pc=c.pc+4 from at4).trans (congrArg (·+4) pc)
  have quotient : (c.mem 46/(c.mem 45+1)).toNat=L/(b+1) := by
    rw [BitVec.toNat_udiv,BitVec.toNat_add,one,bits,len,Nat.mod_eq_of_lt bFits]
  have test : (a.mem 15).msb=decide (L≤ b) := by
    have raw := header_zero_test (show 0< w by omega) (c.mem 46/(c.mem 45+1)) (by rwa [quotient])
    have eqn : (L/(b+1)=0) ↔ L≤ b := by
      constructor
      · intro zero
        by_contra! h
        have yes : 1≤ L/(b+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      · intro h
        exact Nat.div_eq_of_lt (by omega)
    rw [mem4]
    change (c.mem 46/(c.mem 45+1)-1).msb=decide (L≤ b)
    rw [raw,quotient]
    simp only [eqn]
  let u : Config w := {a with pc:=if L≤ b then entry+9 else entry+5}
  have branched : run Q tape c 5=u := by
    change run Q tape c (4+1)=_
    rw [run_succ]
    change step Q tape a=_
    have h : Q[entry+4]?=some (.bltz 15 (entry+9)) := site 4 (by decide)
    rw [step,p4,h]
    by_cases short : L≤ b <;> simp [test,u,short,p4]
  have firstFrame (j : ℕ) (h : j∉({14,15,16}:Finset ℕ)) : u.mem j=c.mem j := by
    change a.mem j=_
    rw [mem4]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp [hashSizeTest,regEval,Assignment.apply,Function.update_of_ne,h]
  have saved (j : ℕ) (h : j∉hashSelectCells) : u.mem j=c.mem j :=
    firstFrame j (fun e=> h ((by decide : ({14,15,16}:Finset ℕ)⊆hashSelectCells) e))
  have firstWrites : u.written⊆c.written∪hashSelectCells := by
    change a.written⊆_
    exact used4.le.trans (Finset.union_subset_union_right (by decide : regCells hashSizeTest⊆hashSelectCells))
  have sameWidth : (u.mem 45).toNat=b := (congrArg BitVec.toNat (firstFrame 45 (by decide))).trans bits
  by_cases short : L≤ b
  · have loc : u.pc=entry+9 := by simp [u,short]
    have setup (j : ℕ) (hj : j<1) : Q[u.pc+j]?=shortHashSetup[j]?.map Assignment.instr := by
      rw [loc]; interval_cases j; exact site 9 (by decide)
    obtain ⟨atJump,words,inp,out,coin,writes⟩ := reg_circuit Q tape shortHashSetup u setup
    let v := run Q tape u 1
    have jump : Q[entry+10]?=some (.jmp shortDest) := site 10 (by decide)
    have vp : v.pc=entry+10 := (show v.pc=u.pc+1 from atJump).trans (congrArg (·+1) loc)
    have total : run Q tape c 7={v with pc:=shortDest} := by
      change run Q tape c ((5+1)+1)=_
      rw [run_succ,run_add,branched]
      change step Q tape v=_
      rw [step,vp,jump]
    have eqn : (u.mem 46).toNat=L := (congrArg BitVec.toNat (firstFrame 46 (by decide))).trans len
    have diff : (u.mem 45-u.mem 46).toNat=b-L := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,eqn,sameWidth]; exact short),sameWidth,eqn]
    simp only [if_pos short,total]
    refine ⟨by trivial,fun _=>?_,fun no=> False.elim ((Nat.not_lt_of_ge short) no),
      inp.trans in4,out.trans out4,coin.trans coin4,?_,?_⟩
    · change (v.mem 5).toNat=_
      rw [show v.mem=regEval shortHashSetup u.mem from words]
      simpa [shortHashSetup,regEval,Assignment.apply,RegOp.eval] using diff
    · intro j outside
      change v.mem j=_
      rw [show v.mem=regEval shortHashSetup u.mem from words]
      have away : j≠5 := fun eq=> outside (eq ▸ (by decide : 5∈hashSelectCells))
      simpa [shortHashSetup,regEval,Assignment.apply,Function.update_of_ne,away] using saved j outside
    · intro s hs
      apply (run_written_mono Q tape c hs).trans
      rw [total]
      exact writes.le.trans (Finset.union_subset firstWrites
        ((by decide : regCells shortHashSetup⊆hashSelectCells).trans Finset.subset_union_right))
  · have loc : u.pc=entry+5 := by simp [u,short]
    have setup (j : ℕ) (hj : j<3) : Q[u.pc+j]?=longHashSetup[j]?.map Assignment.instr := by
      have h := site (5+j) (by omega)
      rw [loc,Nat.add_assoc]
      interval_cases j <;> exact h
    obtain ⟨atJump,words,inp,out,coin,writes⟩ := reg_circuit Q tape longHashSetup u setup
    let v := run Q tape u 3
    have vp : v.pc=entry+8 := (show v.pc=u.pc+3 from atJump).trans (congrArg (·+3) loc)
    have jump : Q[entry+8]?=some (.jmp longDest) := site 8 (by decide)
    have total : run Q tape c 9={v with pc:=longDest} := by
      change run Q tape c ((5+3)+1)=_
      rw [run_succ,run_add,branched]
      change step Q tape v=_
      rw [step,vp,jump]
    have unit : u.mem 14=1 := by change a.mem 14=1; rw [mem4]; simp [hashSizeTest,regEval,Assignment.apply,RegOp.eval]
    have two : (u.mem 14+u.mem 14).toNat=2 := by
      rw [unit,BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega : 1+1<2^w)]
    have remn : b%2=b-2*hashQ b := by unfold hashQ; omega
    simp only [if_neg short,total]
    refine ⟨by trivial,fun yes=> False.elim (short yes),fun _=>?_,inp.trans in4,out.trans out4,coin.trans coin4,?_,?_⟩
    · change (v.mem 4).toNat=_ ∧ (v.mem 5).toNat=_
      rw [show v.mem=regEval longHashSetup u.mem from words]
      simp [longHashSetup,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_udiv,BitVec.toNat_umod,
        two,sameWidth,remn,hashQ]
    · intro j outside
      change v.mem j=_
      rw [show v.mem=regEval longHashSetup u.mem from words]
      have away : j∉({4,5,16}:Finset ℕ) := fun h=> outside ((by decide : ({4,5,16}:Finset ℕ)⊆hashSelectCells) h)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at away
      simpa [longHashSetup,regEval,Assignment.apply,Function.update_of_ne,away] using saved j outside
    · intro s hs
      apply (run_written_mono Q tape c hs).trans
      rw [total]
      exact writes.le.trans (Finset.union_subset firstWrites
        ((by decide : regCells longHashSetup⊆hashSelectCells).trans Finset.subset_union_right))

end ExactPatternStream.HashProof
end

/- Stage.FirstDigestProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

attribute [local irreducible] DynBrooks.run

theorem first_digest_short {Q : Program} {w e σ m j base : ℕ} {u v : Label}
    (site : FirstDigestAt Q e) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e+26)
    (dec : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) a u v) (widths : HashWidths a σ m j)
    (seed : HSeed ((j+2)*levelBits σ m 0) (hashB σ m))
    (gu : Coded σ m 0 u) (gv : Coded σ m 0 v)
    (short : (j+2)*levelBits σ m 0≤ hashB σ m) (room : hashB σ m≤ w) :
    let z:=run Q ω a 22
    z.pc=e+2186 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval _ _ seed
      (keyOf σ m 0 (.guard::(List.replicate j u++[v]))))).toNat ∧
    z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧ (∀ r : ℕ, 60 ≤ r → z.mem r = a.mem r) ∧ z.written⊆a.written∪Finset.range 60 := by
  intro z
  let h:=run Q ω a 5
  obtain ⟨p,mem,inp,out,coins,foot⟩:=reg_circuit Q ω firstDigestShortArgs a (pc.symm ▸ site.shortArgs)
  change h.mem=regEval firstDigestShortArgs a.mem at mem
  have atH : h.pc=e+31 := p.trans (by rw [pc];rfl)
  have args : h.mem 6=a.mem 37 ∧ h.mem 1=a.mem 39 ∧ h.mem 0=a.mem 42 ∧ h.mem 2=a.mem 43 ∧ h.mem 46=a.mem 36 ∧ h.mem 45=a.mem 45 := by
    rw [mem];simp [firstDigestShortArgs,regEval,Assignment.apply,RegOp.eval,Function.update]
  obtain ⟨head,runLabel,nextLabel,count,label,bits⟩:=args
  have arity : a.mem 43=BitVec.ofNat w j := by rw [←dec.runCount,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨p',digest,ins,outs,cur,keep,writes⟩:=first_short_group_probe_digest ω h .guard u v seed
    .guard gu gv short room (atH.symm ▸ site.shortHash) (head.trans dec.head) (runLabel.trans dec.runLabel)
    (nextLabel.trans dec.nextLabel) (count.trans arity) ((congrArg BitVec.toNat label).trans widths.labelBits)
    ((congrArg BitVec.toNat bits).trans widths.bits)
  let b:=run Q ω h 16
  have atB : b.pc=e+47 := p'.trans (by rw [atH])
  have jump : step Q ω b={b with pc:=e+2186} := by rw [step,atB,site.jump]
  have clock : z={b with pc:=e+2186} := by
    change run Q ω a ((5+16)+1)=_
    rw [run_succ,run_add];exact jump
  rw [clock]
  have hw : h.written⊆a.written∪Finset.range 60 := by
    change h.written=a.written∪regCells firstDigestShortArgs at foot
    rw [foot];exact Finset.union_subset_union_right (by decide)
  have high (i : ℕ) (hi : 60 ≤ i) : b.mem i=a.mem i := by
    have outside : i∉({41,37,39,40,59}:Finset ℕ) := by simp;omega
    apply (keep i outside).trans
    rw [show h.mem=regEval firstDigestShortArgs a.mem from mem]
    exact regEval_preserves _ _ _ (by simp [regCells,firstDigestShortArgs];omega)
  exact ⟨rfl,digest,ins.trans inp,outs.trans out,cur.trans coins,high,(writes 16 le_rfl).trans
    (Finset.union_subset hw ((by decide : ({41,37,39,40,59}:Finset ℕ)⊆Finset.range 60).trans Finset.subset_union_right))⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionCountedPlacement -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

theorem projection_kernel_in_arena {w base offset d q bits registers : ℕ}
    (hw : 0 < w) (scratch : 38 ≤ registers) (endBound : offset+d*(4*q+2) ≤ bits) :
    jobKernelCells w base offset d q ⊆ Finset.range registers ∪ guardedRecordArea base bits w := by
  intro r hr
  rcases Finset.mem_union.mp hr with small|cell
  · exact Finset.mem_union_left _ ((Finset.range_mono scratch) small)
  · apply Finset.mem_union_right
    obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp cell
    have bound:= (packed_area_interval.mp
      (show base+(offset+d*(4*q+2))/w+1 ∈ guardedRecordArea base bits w from
        (record_guard_write (base:=base) hw endBound).2)).2
    apply packed_area_interval.mpr
    exact ⟨(Nat.le_add_right _ _).trans lo,hi.trans_lt bound⟩

end ExactPatternStream.HashProof
end

/- Stage.FirstRecordDigest -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

private theorem lemma92FirstRecordDigest_decoded_select_frame {w σ m j base : ℕ} {a z : Config w} {u v : Label}
    (c : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) a u v) (width : HashWidths a σ m j)
    (frame : ∀ i∉hashSelectCells,z.mem i=a.mem i) :
    DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) z u v ∧ HashWidths z σ m j := by
  obtain ⟨h1,h2,h3,h10,h12,h32,h37,h39,h42,h43,h75,h258⟩:=c
  obtain ⟨h45,h36,h46,h34,h35⟩:=width
  constructor <;> constructor <;> simp only [frame 1 (by decide),frame 2 (by decide),frame 3 (by decide),
    frame 10 (by decide),frame 12 (by decide),frame 32 (by decide),frame 37 (by decide),
    frame 39 (by decide),frame 42 (by decide),frame 43 (by decide),frame 75 (by decide),frame 258 (by decide),
    frame 45 (by decide),frame 36 (by decide),frame 46 (by decide),frame 34 (by decide),frame 35 (by decide)] <;> assumption

theorem first_digest_arena {w σ m n j base : ℕ} (hw : 0< w) :
    let b:=hashB σ m
    let q:=hashQ b
    let d:=hashRounds ((j+2)*levelBits σ m 0) b
    let cap:=countHashBits σ m 0 j
    let bits:=(countHeader j).length+countPayloadBits σ m n 0 j
    d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ cap →
    firstDigestCells w σ m j base ⊆ Finset.range 60 ∪ guardedRecordArea base bits w := by
  intro b q d cap bits work
  let start:=(countHeader j).length
  let frames:=start+cap
  let jobs:=frames+(d*(4*q+2)+4*q)
  have payload : start+2*cap≤ bits := by
    dsimp only [bits,start,cap,countPayloadBits];omega
  have stepSize : d*(4*q+2)≤(d+1)*(4*q+2) := Nat.mul_le_mul_right _ (Nat.le_succ d)
  have f : frames+d*(4*q+2)≤ bits := by dsimp only [frames];omega
  have h : jobs+d*(4*q+2)≤ bits := by dsimp only [jobs,frames];omega
  change Finset.range 60 ∪ (jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q) ⊆ _
  exact Finset.union_subset Finset.subset_union_left (Finset.union_subset
    (projection_kernel_in_arena hw (by decide) h) (projection_kernel_in_arena hw (by decide) f))

attribute [local irreducible] DynBrooks.run

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1400000 in
theorem first_digest_run {Q : Program} {w e σ m n j base : ℕ} {u v : Label}
    (site : FirstDigestAt Q e) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (dec : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) c u v)
    (hashWidth : (c.mem 141).toNat=hashB σ m) (labelWidth : (c.mem 142).toNat=levelBits σ m 0)
    (gu : Coded σ m 0 u) (gv : Coded σ m 0 v) :
    let L:=(j+2)*levelBits σ m 0
    let b:=hashB σ m
    let q:=hashQ b
    let d:=hashRounds L b
    let cap:=countHashBits σ m 0 j
    let start:=(countHeader j).length
    let bits:=start+countPayloadBits σ m n 0 j
    ∀ seed : HSeed L b, HeaderImage c base 0 (countHeader j++firstRecordPayload (w:=w) (σ:=σ) (m:=m) (L:=L) n j seed u v) →
    1≤ σ → 60≤ base → levelBits σ m 0≤ w → 4≤ b → b≤ w → 4*q+2≤ w → q*(2*d)≤ cap →
    (b< L → d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ cap) → 2*(L+b+4)<2^w → 2*(j+1)<2^w →
    start+2*cap<2^w → base+(start+2*cap)/w+1<2^w →
    ∃ t, let z:=run Q ω c t
      z.pc=e+2186 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed (keyOf σ m 0 (rootGroup j u v)))).toNat ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ a,a< start+cap ∨ start+2*cap≤ a → readBit z.mem base a=readBit c.mem base a) ∧
      z.written⊆c.written∪(Finset.range 60∪guardedRecordArea base bits w) := by
  intro L b q d cap start bits seed image hs safe rawFits ordinary codeFits wide seedFits work fits small endFit heapFit
  let a:=run Q ω c 15
  obtain ⟨pa,widths,decoded,ia,oa,ka,keepA,footA⟩:=
    first_hash_operands ω c (pc.symm ▸ site.load) dec hashWidth labelWidth (by omega : L<2^w)
  have atA : a.pc=e+15 := pa.trans (congrArg (·+15) pc)
  let sel:=if L≤ b then 7 else 9
  let z:=run Q ω a sel
  obtain ⟨pZ,_,_,iz,oz,kz,keepZ,footZ⟩:=
    select_hash_return (L:=L) (b:=b) ω a atA site.select widths.keyBits widths.bits ordinary codeFits
  change z.pc=(if L≤ b then e+26 else e+48) at pZ
  obtain ⟨decodedZ,widthZ⟩:=lemma92FirstRecordDigest_decoded_select_frame decoded widths keepZ
  have clockZ : run Q ω c (15+sel)=z := run_add ..
  let R:=c.written∪(Finset.range 60∪guardedRecordArea base bits w)
  have low : Finset.range 60⊆R := Finset.subset_union_left.trans Finset.subset_union_right
  have wa : a.written⊆R := footA.trans (Finset.union_subset Finset.subset_union_left low)
  have wz : z.written⊆R := (footZ sel le_rfl).trans (Finset.union_subset wa ((by decide : hashSelectCells⊆Finset.range 60).trans low))
  have endAt (t : ℕ) : run Q ω c (15+sel+t)=run Q ω z t := by rw [run_add,clockZ]
  have heap (i : ℕ) (hi : base ≤ i) : z.mem i=c.mem i := by
    have down : 60 ≤ i := safe.trans hi
    have keep (S : Finset ℕ) (s : S⊆Finset.range 60) : i∉S :=
      fun h=> Nat.not_lt_of_ge down (Finset.mem_range.mp (s h))
    exact (keepZ i (keep _ (by decide))).trans (keepA i (keep _ (by decide)))
  by_cases short : L≤ b
  · have ps : z.pc=e+26 := by simpa only [show L≤ b from short,if_true] using pZ
    obtain ⟨ret,digest,ins,outs,coins,kept,writes⟩:=first_digest_short site ω z ps decodedZ widthZ seed gu gv short codeFits
    refine ⟨15+sel+22,?_⟩
    dsimp only
    rw [endAt]
    exact ⟨ret,digest,ins.trans (iz.trans ia),outs.trans (oz.trans oa),coins.trans (kz.trans ka),
      fun x _ => by unfold readBit;rw [kept _ (safe.trans (Nat.le_add_right ..)),heap _ (Nat.le_add_right ..)],
      writes.trans (Finset.union_subset wz low)⟩
  · have long : b< L := lt_of_not_ge short
    have pl : z.pc=e+48 := by simpa only [short,if_false] using pZ
    have img : HeaderImage z base 0 (countHeader j++firstRecordPayload (w:=w) (σ:=σ) (m:=m) (L:=L) n j seed u v) := by
      intro i hi
      rw [readBit,heap _ (Nat.le_add_right base _)]
      exact image i hi
    have payload := ((header_image_append_iff z (countHeader j) (firstRecordPayload (w:=w) (σ:=σ) (m:=m) (L:=L) n j seed u v)).mp img).2
    let tail:=(Nat.clog 2 (j+2)+1)*slotBits (kCnt σ m) n+3
    let st:=learnedCallbackState (σ:=σ) (m:=m) (i:=0) (w:=w) seed j u v
    have placed : HeaderImage z base start (countedCallbackFields (h:=cap) counterRecordSeed tail st) := by
      simpa only [Nat.zero_add,firstRecordPayload,start,cap,tail,st] using payload
    have cast (i x : ℕ) (h : (z.mem i).toNat=x) : z.mem i=BitVec.ofNat w x := by
      rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨t,ret,digest,ins,outs,coins,outside,writes⟩:=first_learned_from_scan_masked (i:=0) (start:=start)
      site.longHash ω z pl .guard u v .guard gu gv (cast 1 _ decodedZ.offset) decodedZ.word decodedZ.heap
      (cast 10 _ decodedZ.depth) (cast 12 _ decodedZ.count) widthZ.scale widthZ.root widthZ.labelBits decodedZ.prime
      decodedZ.head decodedZ.runLabel decodedZ.nextLabel decodedZ.runCount hs rawFits safe st placed ordinary
      codeFits long wide seedFits (work long) fits small (by simpa only [two_mul,Nat.add_assoc] using endFit)
      (by simpa only [two_mul,Nat.add_assoc] using heapFit)
    let frames:=start+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    let U:=firstDigestCells w σ m j base
    have room : U⊆Finset.range 60 ∪ guardedRecordArea base bits w :=
      first_digest_arena (by omega : 0< w) (work long)
    have rlow : Finset.range 60⊆U := Finset.subset_union_left
    obtain ⟨left,right⟩:=counted_group_footprints w b base jobs frames d
    have kernel : insert 37 (insert 56 (groupStartCells w base jobs frames d q))∪
          projectionGroupCells w b base jobs frames d∪Finset.range 60 ⊆ U :=
      Finset.union_subset (Finset.union_subset (Finset.insert_subset (rlow (by decide))
        (Finset.insert_subset (rlow (by decide)) left)) right) rlow
    have last := (writes t le_rfl).1.trans (Finset.union_subset wz (kernel.trans (room.trans Finset.subset_union_right)))
    have protectedBits (x : ℕ) (hx : x< start+cap ∨ start+2*cap≤ x) :
        readBit (run Q ω z t).mem base x = readBit c.mem base x := by
      have bound:=work long
      apply (outside x (by
        change x< start+cap ∨ start+cap+(d*(4*q+2)+4*q)+(d+1)*(4*q+2)≤ x
        omega)).trans
      unfold readBit
      rw [heap _ (Nat.le_add_right ..)]
    refine ⟨15+sel+t,?_⟩
    dsimp only
    rw [endAt]
    exact ⟨ret,digest,ins.trans (iz.trans ia),outs.trans (oz.trans oa),coins.trans (kz.trans ka),protectedBits,last⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem solution {Q : Program} {w e σ m n j base : ℕ} {u v : Label}
    (site : FirstDigestAt Q e) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (dec : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) c u v)
    (hashWidth : (c.mem 141).toNat=hashB σ m) (labelWidth : (c.mem 142).toNat=levelBits σ m 0)
    (gu : Coded σ m 0 u) (gv : Coded σ m 0 v) :
    let L:=(j+2)*levelBits σ m 0
    let b:=hashB σ m
    let q:=hashQ b
    let d:=hashRounds L b
    let cap:=countHashBits σ m 0 j
    let start:=(countHeader j).length
    let bits:=start+countPayloadBits σ m n 0 j
    ∀ seed : HSeed L b, HeaderImage c base 0 (countHeader j++firstRecordPayload (w:=w) (σ:=σ) (m:=m) (L:=L) n j seed u v) →
    1≤ σ → 60≤ base → levelBits σ m 0≤ w → 4≤ b → b≤ w → 4*q+2≤ w → q*(2*d)≤ cap →
    (b< L → d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ cap) → 2*(L+b+4)<2^w → 2*(j+1)<2^w →
    start+2*cap<2^w → base+(start+2*cap)/w+1<2^w →
    ∃ t, let z:=run Q ω c t
      z.pc=e+2186 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed (keyOf σ m 0 (rootGroup j u v)))).toNat ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ a,a< start+cap ∨ start+2*cap≤ a → readBit z.mem base a=readBit c.mem base a) ∧
      z.written⊆c.written∪(Finset.range 60∪guardedRecordArea base bits w) :=
  @ExactPatternStream.ImplementationProof.first_digest_run Q w e σ m n j base u v site ω c pc dec hashWidth labelWidth gu gv
