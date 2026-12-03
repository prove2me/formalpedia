-- Prove2me | solution 1 for ExactPatternStream.HashProof.first_learned_from_scan_masked
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:37:00.30184+00:00
-- url     : https://prove2.me/submissions/2f5c308c-378a-4a55-b3b2-ba22d3c8bf4a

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

/- Stage.Registers -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem step_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) :
    (step Q ω c).written ⊆ R := by
  cases hf : Q[c.pc]? with
  | none => simpa [step, hf] using hc
  | some I =>
    have hI := bound I (List.mem_of_getElem? hf)
    cases I <;> simp only [step, hf, WritesWithin, Config.assign] at hI ⊢
    all_goals first
      | exact hc
      | exact Finset.insert_subset hI hc
      | exact False.elim hI
      | split <;> exact hc
      | split <;> first | exact hc | exact Finset.insert_subset hI hc

theorem run_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) (t : ℕ) :
    (run Q ω c t).written ⊆ R := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [run_succ]; exact step_within ω bound _ ih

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

theorem charged_bits {base bits w : ℕ} {c : Config w}
    (h : c.written ⊆ footprint base bits w) : spaceBits w c ≤ bits+(base+1)*w := by
  have hcard := Finset.card_le_card h
  simp only [footprint,Finset.card_range] at hcard
  have hsize := Nat.mul_le_mul_left w hcard
  have hdiv := Nat.div_mul_le_self (bits+w-1) w
  unfold spaceBits
  nlinarith [Nat.sub_le (bits+w) 1]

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

theorem inline_append (pre Q next : Program) (i : ℕ) (hi : i< Q.length) :
    (pre++Q++next)[pre.length+i]?=Q[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

end ExactPatternStream.MachineProof
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem atBoundary_append (pre Q post : Program) (s : ℕ) (hs : s≤ Q.length) :
    AtBoundary (pre ++ (Q.take s).map (offsetInstr pre.length) ++ post) Q pre.length s := by
  intro i hi
  rw [inline_append pre _ post i (by simpa [List.length_take,Nat.min_eq_left hs] using hi)]
  simp [hi]

theorem atBoundary_step {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (ω : ℕ → BitVec w) (c : Config w) (below : c.pc< s) :
    step P ω (atBase b c)=atBase b (step Q ω c) := by
  have inst:=contains c.pc below
  cases eqn : Q[c.pc]? with
  | none => simp [step,atBase,inst,eqn]
  | some I =>
    simp only [eqn,Option.map_some] at inst
    cases I <;> simp only [step,atBase,inst,eqn,offsetInstr,Config.assign]
    all_goals first | rfl | simp [Nat.add_assoc]
    all_goals split <;> rfl

private theorem lemma92InlineBoundary_frozen {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (h : step Q ω c=c) (t : ℕ) : run Q ω c t=c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,ih,h]

theorem inline_to_boundary {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length ≤ s+1) (atExit : Q[s]?=none ∨ Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=s) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  classical
  have ex : ∃ t,(run Q ω c t).pc=s := ⟨t,atT ▸ exitPC⟩
  let k:=Nat.find ex
  have hit : (run Q ω c k).pc=s := Nat.find_spec ex
  have kt : k≤ t := Nat.find_min' ex (atT ▸ exitPC)
  have track {j l : ℕ} (hj : j≤ l) (h : step Q ω (run Q ω c j)=run Q ω c j) :
      run Q ω c l=run Q ω c j := by
    rw [show l=j+(l-j) by omega,run_add,lemma92InlineBoundary_frozen ω _ h]
  have same : run Q ω c k=d :=
    (track kt (by rcases atExit with h|h <;> simp [step,hit,h])).symm.trans atT
  have below (j : ℕ) (hj : j< k) : (run Q ω c j).pc< s := by
    have ne : (run Q ω c j).pc≠s := Nat.find_min ex hj
    by_contra! ge
    have bound : Q.length≤(run Q ω c j).pc := by omega
    have stuck := track hj.le (by simp [step,List.getElem?_eq_none bound])
    exact ne (stuck ▸ hit)
  have states (j : ℕ) (hj : j≤ k) : run P ω (atBase b c) j=atBase b (run Q ω c j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [run_succ,run_succ,ih (by omega),atBoundary_step contains ω _ (below j (by omega))]
  exact ⟨k,kt,(states k le_rfl).trans (congrArg (atBase b) same),states⟩

theorem inline_to_halt {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length=s+1) (atExit : Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (reach : Reach Q ω c d) (exitPC : d.pc=s) :
    ∃ k, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  obtain ⟨t,atT⟩:=reach
  obtain ⟨k,_,done,trace⟩:=inline_to_boundary contains length.le (.inr atExit) ω c d t atT exitPC
  exact ⟨k,done,trace⟩

theorem inline_to_end {P Q : Program} {b w : ℕ} (contains : AtBoundary P Q b Q.length)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=Q.length) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) :=
  inline_to_boundary contains (Nat.le_succ _) (.inl (List.getElem?_eq_none le_rfl)) ω c d t atT exitPC

end ExactPatternStream.MachineProof
end

/- Stage.PackedRecordArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem decode_reversed_test_bits {c d : Nat} (fit : c<2^d) :
    (BitVec.ofBoolListBE ((List.range d).reverse.map fun j => c.testBit j)).toNat=c := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (BitVec.ofBoolListBE ((List.range d).reverse.map fun j => c.testBit j)).getLsbD j=c.testBit j
  rw [BitVec.getLsbD_ofBoolListBE,show ((List.range d).reverse.map fun j => c.testBit j).length=d by simp]
  by_cases h : j< d
  · have valid : d-1-j< d := by omega
    have rev : d-1-(d-1-j)=j := by omega
    simp [h,List.getD_eq_getElem?_getD,valid,List.getElem_reverse,rev]
  · have p : 2^d≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    simp [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit p)]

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

/- Stage.CounterSeedCoordinates -/
section
namespace ExactPatternStream.CounterProof

theorem counter_seed_coordinate {D q : Nat} (row : Fin D → Nat × Nat)
    (r : Fin D) (second : Bool) {j : Nat} (hj : j< q) :
    counterSeedBit row q (q*(2*r.val+second.toNat)+j) =
      (if second then (row r).2 else (row r).1).testBit j := by
  have div : (q*(2*r.val+second.toNat)+j)/q = 2*r.val+second.toNat := by
    rw [Nat.mul_add_div (by omega : 0< q),Nat.div_eq_of_lt hj,Nat.add_zero]
  have md : (q*(2*r.val+second.toNat)+j)%q=j := by
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hj]
  have hr := r.isLt
  have roundEq : (2*r.val+second.toNat)/2 = r.val := by cases second <;> simp [Bool.toNat] <;> omega
  have sideEq : (2*r.val+second.toNat)%2 = second.toNat := by cases second <;> simp [Bool.toNat] <;> omega
  simp only [counterSeedBit,div,md,roundEq,sideEq,dif_pos hr,if_neg (show q≠0 by omega)]
  cases second <;> rfl

theorem counter_seed_position {D q : Nat} (r : Fin D) (second : Bool)
    {j : Nat} (hj : j< q) : q*(2*r.val+second.toNat)+j < q*(2*D) := by
  have h := r.isLt
  calc
    _ < q*(2*r.val+second.toNat)+q := Nat.add_lt_add_left hj _
    _ = q*(2*r.val+second.toNat+1) := by rw [Nat.mul_succ]
    _ ≤ _ := Nat.mul_le_mul_left q (by cases second <;> simp [Bool.toNat] <;> omega)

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

/- Stage.LabelWordBits -/
section
namespace ExactPatternStream.MachineProof

theorem label_word_read_bit {w : Nat} (bits : List Bool) (fit : bits.length ≤ w)
    (j : Nat) (index : j < bits.length) :
    (((BitVec.ofBoolListBE bits).setWidth w >>> (bits.length-1-j)) &&& 1).toNat =
      (bits.getD j false).toNat := by
  let v := (BitVec.ofBoolListBE bits).setWidth w
  have shift : bits.length-1-j < bits.length := by omega
  have back : bits.length-1-(bits.length-1-j) = j := by omega
  have hw : 0 < w := by omega
  have hwShift : bits.length-1-j < w := Nat.lt_of_lt_of_le shift fit
  have low : v.getLsbD (bits.length-1-j) = bits.getD j false := by
    simp only [v,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListBE,
      decide_eq_true hwShift,decide_eq_true shift,back,Bool.true_and]
  change ((v >>> (bits.length-1-j)) &&& (1#w)).toNat = _
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD,BitVec.toNat_setWidth_of_le hw,
    BitVec.toNat_ofBool,BitVec.getLsbD_ushiftRight]
  simpa only [Nat.add_zero] using congrArg Bool.toNat low

end ExactPatternStream.MachineProof
end

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

theorem packed_label_shift_mask {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) (j : ℕ) (hj : j < levelBits σ m i) :
    (((packedLabelWord w σ m i x) >>> (levelBits σ m i-1-j)) &&& 1).toNat =
      ((codeLabel σ m i x).getD j false).toNat := by
  simpa only [packedLabelWord,code_width legal] using
    label_word_read_bit (codeLabel σ m i x) ((code_width legal).trans_le fit) j
      (hj.trans_eq (code_width legal).symm)

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionJobBank -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionJobBank_find_job_depth (counts : Nat → Nat) (d i : Nat) (inside : i ≤ d)
    (hit : counts i ≠ 0) (absent : ∀ j, i < j → counts j=0) :
    findJobDepth counts d=some i := by
  induction d with
  | zero =>
      have h : i=0 := by omega
      subst i
      simp [findJobDepth,hit]
  | succ d ih =>
      by_cases top : i=d+1
      · subst i
        simp [findJobDepth,hit]
      · have higher : i< d+1 := by omega
        rw [findJobDepth,if_pos (absent (d+1) higher)]
        exact ih (by omega)

private theorem lemma92ProjectionJobBank_jobs_above {d j : Nat} {xs : List (Nat × Nat)}
    (h : orderedJobs d xs) (above : d < j) : jobsAt j xs=[] := by
  induction xs generalizing d with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨i,x⟩:=t
      obtain ⟨hi,tail⟩:=h
      have hji : j ≠ i := by omega
      simp [jobsAt,hji,ih tail (Nat.lt_of_le_of_lt hi above)]

theorem job_bank_top (i x : Nat) (rest : List (Nat × Nat)) (tail : orderedJobs i rest) :
    (jobsAt i ((i,x)::rest)).head?=some x ∧
      ∀ j, i < j → jobsAt j ((i,x)::rest)=[] := by
  refine ⟨by simp [jobsAt],?_⟩
  intro j hi
  exact lemma92ProjectionJobBank_jobs_above (show orderedJobs i ((i,x)::rest) from ⟨Nat.le_refl _,tail⟩) hi

theorem job_bank_scan (d i x : Nat) (rest : List (Nat × Nat)) (ord : orderedJobs d ((i,x)::rest)) :
    let counts := fun j=> (jobsAt j ((i,x)::rest)).length
    findJobDepth counts d=some i := by
  have absent:= (job_bank_top i x rest ord.2).2
  apply lemma92ProjectionJobBank_find_job_depth _ d i ord.1
  · simp [jobsAt]
  · intro j hi
    rw [absent j hi]
    rfl

theorem job_bank_children (i a b j : Nat) (rest : List (Nat × Nat)) (tail : orderedJobs i rest) :
    jobsAt j ((i+1,a)::(i+1,b)::rest)=
      if j=i+1 then [a,b] else jobsAt j rest := by
  by_cases same : j=i+1
  · subst j
    simp [jobsAt,lemma92ProjectionJobBank_jobs_above tail (Nat.lt_succ_self i)]
  · simp [jobsAt,same]

theorem job_bank_dispatch (d i x a b : Nat) (rest : List (Nat × Nat))
    (source : orderedJobs d ((i,x)::rest)) (bounded : boundedJobs ((i,x)::rest)) :
    orderedJobs d rest ∧ boundedJobs rest ∧
      orderedJobs (max d (i+1)) ((i+1,a)::(i+1,b)::rest) ∧ boundedJobs ((i+1,a)::(i+1,b)::rest) := by
  have weaken {r s : Nat} {xs : List (Nat × Nat)} (ord : orderedJobs r xs) (h : r ≤ s) :
      orderedJobs s xs := by
    rcases xs with _|⟨⟨j,y⟩,ys⟩
    · exact True.intro
    · exact ⟨Nat.le_trans ord.1 h,ord.2⟩
  obtain ⟨hi,tail⟩:=source
  have restBound : boundedJobs rest := by
    intro j
    have v:=bounded j
    by_cases same : j=i
    · simp only [jobsAt,if_pos same,List.length_cons] at v
      omega
    · simpa only [jobsAt,if_neg same] using v
  refine ⟨weaken tail hi,restBound,⟨Nat.le_max_right _ _,Nat.le_refl _,weaken tail (Nat.le_succ i)⟩,?_⟩
  intro j
  rw [job_bank_children i a b j rest tail]
  split
  · exact Nat.le_refl 2
  · exact restBound j

theorem job_bank_dispatch_below {d i x a b : Nat} (rest : List (Nat × Nat))
    (internal : i< d) (source : orderedJobs d ((i,x)::rest)) (bounded : boundedJobs ((i,x)::rest)) :
    orderedJobs d ((i+1,a)::(i+1,b)::rest) ∧ boundedJobs ((i+1,a)::(i+1,b)::rest) := by
  obtain ⟨_,_,ordered,cap⟩:=job_bank_dispatch d i x a b rest source bounded
  rw [Nat.max_eq_left internal] at ordered
  exact ⟨ordered,cap⟩

end ExactPatternStream.HashProof
end

/- Stage.PackedProjectionDigits -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92PackedProjectionDigits_join_lt {m n lo hi : Nat} (hlo : lo < m) (hhi : hi < n) :
    lo+m*hi < m*n := by
  have h := Nat.mul_le_mul_left m (show hi+1 ≤ n by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem frame_digits_fit (q tag first second alpha beta : Nat)
    (htag : tag < 4) (hf : first < 2^q) (hs : second < 2^q) (ha : alpha < 2^q) (hb : beta < 2^q) :
    frameDigits q tag first second alpha beta < 2^(4*q+2) := by
  have ab := lemma92PackedProjectionDigits_join_lt ha hb
  have sab := lemma92PackedProjectionDigits_join_lt hs ab
  have fsab := lemma92PackedProjectionDigits_join_lt hf sab
  refine Nat.lt_of_lt_of_le (lemma92PackedProjectionDigits_join_lt htag fsab) ?_
  rw [show 4*q+2=2+(q+(q+(q+q))) by omega]
  simp only [Nat.pow_add] <;> exact Nat.le_refl _

private theorem lemma92PackedProjectionDigits_div_join {m lo hi : Nat} (hlo : lo < m) : (lo+m*hi)/m=hi := by
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hlo,Nat.zero_add]

theorem frame_digits_decode (q w tag first second alpha beta : Nat) (x shift : BitVec w)
    (repr : x.toNat=frameDigits q tag first second alpha beta) (reprShift : shift.toNat=q)
    (hw : 3 ≤ w) (width : q < w) (htag : tag < 4)
    (hf : first < 2^q) (hs : second < 2^q) (ha : alpha < 2^q) (hb : beta < 2^q) :
    let unit : BitVec w := 1
    let radix := unit <<< shift.toNat
    let two := unit+unit
    let low := unit <<< two.toNat
    let z := x >>> two.toNat
    let z₁ := z >>> shift.toNat
    let z₂ := z₁ >>> shift.toNat
    let z₃ := z₂ >>> shift.toNat
    (BitVec.umod x low).toNat=tag ∧ (BitVec.umod z radix).toNat=first ∧
      (BitVec.umod z₁ radix).toNat=second ∧ (BitVec.umod z₂ radix).toNat=alpha ∧
        (BitVec.umod z₃ radix).toNat=beta := by
  have p4 : (4:Nat) < 2^w := Nat.lt_of_lt_of_le (by decide : 4 < 2^3)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  have p2 : 2 < 2^w := by omega
  have p1 : 1 < 2^w := by omega
  have small : 2^q < 2^w := Nat.pow_lt_pow_right (by decide) width
  simp [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.umod_eq,BitVec.toNat_umod,
    BitVec.toNat_add,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,repr,reprShift,p1,p2,p4,small,
    frameDigits,lemma92PackedProjectionDigits_div_join,htag,hf,hs,ha,hb,Nat.mod_eq_of_lt]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankEncoding -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionJobBankEncoding_job_value_fits (i : Nat) (xs : List (Nat × Nat)) (p : Nat)
    (fit : ∀ z ∈ xs, z.2 < p) : ∀ x ∈ jobsAt i xs, x < p := by
  induction xs with
  | nil => simp [jobsAt]
  | cons z zs ih =>
      obtain ⟨j,v⟩:=z
      have rest : ∀ r ∈ zs,r.2< p := fun r hr=> fit r (List.mem_cons_of_mem _ hr)
      by_cases atDepth : i=j
      · intro x hx
        simp only [jobsAt,if_pos atDepth] at hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact fit _ List.mem_cons_self
        · exact ih rest x hx
      · simpa [jobsAt,atDepth] using ih rest

private theorem lemma92ProjectionJobBankEncoding_default_lt (xs : List Nat) (i p : Nat)
    (hp : 0< p) (fit : ∀ x ∈ xs,x< p) : xs.getD i 0< p := by
  induction xs generalizing i with
  | nil => simpa [List.getD] using hp
  | cons x xs ih =>
      cases i with
      | zero => exact fit _ List.mem_cons_self
      | succ i => exact ih i (fun z hz=> fit z (List.mem_cons_of_mem _ hz))

theorem job_record_fits (q i : Nat) (xs : List (Nat × Nat)) (bound : boundedJobs xs)
    (values : ∀ z ∈ xs, z.2 < 2^q) : packedJobRecord q i xs < 2^(4*q+2) := by
  have positive : 0<2^q := Nat.pow_pos (by decide)
  have fit := lemma92ProjectionJobBankEncoding_job_value_fits i xs (2^q) values
  exact frame_digits_fit q _ _ _ _ _ (Nat.lt_of_le_of_lt (bound i) (by decide : 2<4))
    (lemma92ProjectionJobBankEncoding_default_lt (jobsAt i xs) 0 _ positive fit)
    (lemma92ProjectionJobBankEncoding_default_lt (jobsAt i xs) 1 _ positive fit) positive positive

theorem job_record_children (q i a b : Nat) (rest : List (Nat × Nat)) (tail : orderedJobs i rest) :
    packedJobRecord q (i+1) ((i+1,a)::(i+1,b)::rest) = frameDigits q 2 a b 0 0 := by
  unfold packedJobRecord
  rw [job_bank_children i a b (i+1) rest tail,if_pos rfl]
  rfl

theorem job_record_other_depth (q i a b j : Nat) (rest : List (Nat × Nat))
    (tail : orderedJobs i rest) (outside : j≠i+1) :
    packedJobRecord q j ((i+1,a)::(i+1,b)::rest) = packedJobRecord q j rest := by
  unfold packedJobRecord
  rw [job_bank_children i a b j rest tail,if_neg outside]

theorem job_bank_image_size (d q : Nat) (xs : List (Nat × Nat)) :
    (packedJobBankImage d q xs).length=(d+1)*(4*q+2) := by
  have size (rows : List Nat) :
      (rows.flatMap (fun i=> List.ofFn (fun j : Fin (4*q+2)=>
        (packedJobRecord q i xs).testBit j.val))).length=rows.length*(4*q+2) := by
    induction rows with
    | nil => simp
    | cons i rest ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons]
        exact (Nat.add_comm (4*q+2) (rest.length*(4*q+2))).trans
          (Nat.succ_mul rest.length (4*q+2)).symm
  simpa only [packedJobBankImage,List.length_range] using size (List.range (d+1))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDriver -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionJobDriver_scan_empty (d : Nat) : findJobDepth (fun _=>0) d=none := by
  induction d with
  | zero => rfl
  | succ d ih => simp [findJobDepth,ih]

private theorem lemma92ProjectionJobDriver_setSlots_pop (i x : Nat) (more : List (Nat × Nat)) :
    lemma92ProjectionJobDriver_setSlots (fun j=> jobsAt j ((i,x)::more)) i (jobsAt i more)=fun j=> jobsAt j more := by
  funext j
  by_cases same : j=i
  · subst j
    simp [lemma92ProjectionJobDriver_setSlots]
  · simp [lemma92ProjectionJobDriver_setSlots,jobsAt,same]

private theorem lemma92ProjectionJobDriver_setSlots_children (i y z : Nat) (more : List (Nat × Nat))
    (ord : orderedJobs i more) :
    lemma92ProjectionJobDriver_setSlots (fun j=> jobsAt j more) (i+1) [y,z]=fun j=> jobsAt j ((i+1,y)::(i+1,z)::more) := by
  funext j
  exact (job_bank_children i y z j more ord).symm

theorem projection_slot_step_exact {S : Type} (d : Nat) (lane : ProjectionLane S)
    (s : ProjectionJobs S) (order : orderedJobs d s.pending) :
    projectionSlotStep d lane (jobSlotsOf s)=jobSlotsOf (projectionJobStep d lane s) := by
  cases s with
  | mk state pending =>
    cases pending with
    | nil =>
      have absent : findJobDepth (fun j=>(jobsAt j []).length) d=none := lemma92ProjectionJobDriver_scan_empty d
      simp [projectionSlotStep,jobSlotsOf,projectionJobStep,absent]
    | cons job more =>
      obtain ⟨i,x⟩:=job
      have ord : orderedJobs d ((i,x)::more) := order
      have top := job_bank_scan d i x more ord
      have current : jobsAt i ((i,x)::more)=x::jobsAt i more := by simp [jobsAt]
      simp only [projectionSlotStep,jobSlotsOf,projectionJobStep,top,current,lemma92ProjectionJobDriver_setSlots_pop]
      rcases act : lane state i x with ⟨next,emit⟩
      cases emit with
      | none => simp [act]
      | some pair =>
        obtain ⟨y,z⟩:=pair
        by_cases inner : i< d
        · simp [act,if_pos inner,lemma92ProjectionJobDriver_setSlots_children i y z more ord.2]
        · simp [act,if_neg inner]

theorem projection_job_step_invariant {S : Type} (d p : Nat) (lane : ProjectionLane S)
    (safe : LaneValues p lane) (s : ProjectionJobs S) (inv : JobInvariant d p s) :
    JobInvariant d p (projectionJobStep d lane s) := by
  cases s with
  | mk state pending =>
    cases pending with
    | nil => exact inv
    | cons job more =>
      obtain ⟨i,x⟩:=job
      obtain ⟨order,bound,value⟩:=inv
      change orderedJobs d ((i,x)::more) at order
      change boundedJobs ((i,x)::more) at bound
      change ∀ z∈((i,x)::more),z.2< p at value
      have restValid (u : Nat × Nat) (hu : u∈more) : u.2< p :=
        value u (List.mem_cons_of_mem _ hu)
      obtain ⟨restOrder,restBound,_,_⟩:=job_bank_dispatch d i x 0 0 more order bound
      have old : JobInvariant d p ⟨state,more⟩ := ⟨restOrder,restBound,restValid⟩
      have input : x< p := value _ List.mem_cons_self
      rcases h : lane state i x with ⟨state',emit⟩
      cases emit with
      | none => simpa [projectionJobStep,h,JobInvariant] using old
      | some pair =>
        obtain ⟨y,z⟩:=pair
        by_cases inner : i< d
        · simp only [projectionJobStep,h,if_pos inner]
          obtain ⟨order',bound'⟩:=job_bank_dispatch_below (a:=y) (b:=z) more inner order bound
          obtain ⟨hy,hz⟩:=safe state i x y z input (by rw [h])
          refine ⟨order',bound',?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact hy
          · rcases List.mem_cons.mp hv with rfl|hv
            · exact hz
            · exact restValid v hv
        · simpa [projectionJobStep,h,if_neg inner,JobInvariant] using old

private theorem lemma92ProjectionJobDriver_ticket_positive {d i : Nat} (inRange : i≤ d) : 0< jobTicket d i := by
  have h : 2^0<2^(d+1-i) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold jobTicket
  omega

private theorem lemma92ProjectionJobDriver_ticket_children {d i : Nat} (internal : i< d) :
    2*jobTicket d (i+1)+1=jobTicket d i := by
  let e:=d+1-(i+1)
  have step : d+1-i=e+1 := by
    dsimp [e]
    omega
  have positive : 0<2^e := Nat.pow_pos (by decide)
  unfold jobTicket
  change 2*(2^e-1)+1=2^(d+1-i)-1
  rw [step,Nat.pow_succ]
  omega

theorem projection_job_rank_decreases {S : Type} (d : Nat) (lane : ProjectionLane S)
    (s : ProjectionJobs S) (ordered : orderedJobs d s.pending) (live : s.pending≠[]) :
    projectionJobRank d (projectionJobStep d lane s).pending < projectionJobRank d s.pending := by
  rcases s with ⟨state,_|⟨⟨i,x⟩,more⟩⟩
  · exact False.elim (live rfl)
  have inRange : i≤ d := ordered.1
  have positive := lemma92ProjectionJobDriver_ticket_positive inRange
  rcases act : lane state i x with ⟨next,_|⟨y,z⟩⟩
  · simp only [projectionJobStep,act,projectionJobRank]
    omega
  · by_cases internal : i< d
    · have h := lemma92ProjectionJobDriver_ticket_children internal
      simp only [projectionJobStep,act,if_pos internal,projectionJobRank]
      omega
    · simp only [projectionJobStep,act,if_neg internal,projectionJobRank]
      omega

theorem projection_driver_invariant {S : Type} (d p : Nat) (lane : ProjectionLane S)
    (safe : LaneValues p lane) (t : Nat) (s : ProjectionJobs S) (inv : JobInvariant d p s) :
    JobInvariant d p (projectionJobRun d lane t s) ∧
      projectionSlotRun d lane t (jobSlotsOf s)=jobSlotsOf (projectionJobRun d lane t s) := by
  induction t generalizing s with
  | zero => exact ⟨inv,rfl⟩
  | succ t ih =>
    rw [projectionJobRun,projectionSlotRun,projection_slot_step_exact d lane s inv.1]
    exact ih (projectionJobStep d lane s) (projection_job_step_invariant d p lane safe s inv)

theorem projection_driver_terminates {S : Type} (d p : Nat) (lane : ProjectionLane S)
    (safe : LaneValues p lane) (t : Nat) (s : ProjectionJobs S) (inv : JobInvariant d p s)
    (fuel : projectionJobRank d s.pending≤ t) :
    (projectionJobRun d lane t s).pending=[] := by
  induction t generalizing s with
  | zero =>
    rcases s with ⟨state,_|⟨⟨i,x⟩,more⟩⟩
    · rfl
    · have ord : orderedJobs d ((i,x)::more) := inv.1
      have positive := lemma92ProjectionJobDriver_ticket_positive ord.1
      change jobTicket d i+projectionJobRank d more≤0 at fuel
      omega
  | succ t ih =>
    by_cases live : s.pending=[]
    · have same : projectionJobStep d lane s=s := by
        unfold projectionJobStep
        rw [live]
      rw [projectionJobRun,same]
      apply ih s inv
      rw [live]
      exact Nat.zero_le _
    · have rank := projection_job_rank_decreases d lane s inv.1 live
      rw [projectionJobRun]
      exact ih _ (projection_job_step_invariant d p lane safe s inv) (by omega)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDriverWorkspace -/
section
namespace ExactPatternStream.HashProof

theorem projection_job_interval_fits (q d i : Nat) (inRange : i≤ d) :
    i*(4*q+2)+(4*q+2) ≤ (d+1)*(4*q+2) := by
  rw [←Nat.succ_mul i (4*q+2)]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ inRange)

theorem projection_driver_single_ready {S : Type} (d p : Nat) (lane : ProjectionLane S)
    (safe : LaneValues p lane) (state : S) (x : Nat) (fit : x< p) :
    let initial : ProjectionJobs S:=⟨state,[(0,x)]⟩
    let final:=projectionSlotRun d lane (jobTicket d 0) (jobSlotsOf initial)
    ∀ i, final.slots i=[] := by
  let initial : ProjectionJobs S:=⟨state,[(0,x)]⟩
  have inv : JobInvariant d p initial := by
    refine ⟨⟨Nat.zero_le _,True.intro⟩,?_,?_⟩
    · intro i
      by_cases here : i=0 <;> simp [initial,jobsAt,here]
    · intro z hz
      have eq : z=(0,x) := List.mem_singleton.mp hz
      simpa only [eq] using fit
  have limit : projectionJobRank d initial.pending≤ jobTicket d 0 := Nat.le_refl _
  have done:=projection_driver_terminates d p lane safe (jobTicket d 0) initial inv limit
  have exactRun:=(projection_driver_invariant d p lane safe (jobTicket d 0) initial inv).2
  change ∀ i : Nat, (projectionSlotRun d lane (jobTicket d 0) (jobSlotsOf initial)).slots i=[]
  intro i
  rw [exactRun]
  change jobsAt i (projectionJobRun d lane (jobTicket d 0) initial).pending=[]
  rw [done]
  rfl

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBits -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionJobBits_row_bit {width : Nat} (f : Nat → Fin width → Bool) (rows : List Nat)
    (i j : Nat) (hi : i< rows.length) (hj : j< width) :
    (rows.flatMap (fun r=> List.ofFn (f r)))[i*width+j]?=some (f rows[i] ⟨j,hj⟩) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rest ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have inside : j<(List.ofFn (f r)).length := by simpa using hj
      rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside,List.getElem_ofFn]
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      have inside : (List.ofFn (f r)).length≤(i+1)*width+j := by
        rw [List.length_ofFn,Nat.succ_mul]
        omega
      rw [List.getElem?_append_right inside,List.length_ofFn,Nat.succ_mul]
      rw [show i*width+width+j-width=i*width+j by omega]
      exact ih i (by simpa using hi)

theorem projection_job_image_bit (d q i j : Nat) (jobs : List (Nat×Nat))
    (index : i≤ d) (bit : j<4*q+2) :
    (packedJobBankImage d q jobs)[i*(4*q+2)+j]?=some ((packedJobRecord q i jobs).testBit j) := by
  have inside : i<(List.range (d+1)).length := by simpa using Nat.lt_succ_of_le index
  simpa only [packedJobBankImage,List.getElem_range] using
    lemma92ProjectionJobBits_row_bit (fun r b=>(packedJobRecord q r jobs).testBit b.val) (List.range (d+1)) i j inside bit

theorem projection_job_record_occupancy (q i : Nat) (jobs : List (Nat×Nat))
    (bound : boundedJobs jobs) :
    packedJobRecord q i jobs % 4=(jobsAt i jobs).length := by
  simp only [packedJobRecord,frameDigits,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (bound i) (by decide))

theorem projection_job_scan_packed (d q i x : Nat) (more : List (Nat×Nat))
    (order : orderedJobs d ((i,x)::more)) (bound : boundedJobs ((i,x)::more)) :
    findJobDepth (fun j=> packedJobRecord q j ((i,x)::more)%4) d=some i := by
  have tags : (fun j=> packedJobRecord q j ((i,x)::more)%4)=
      (fun j=>(jobsAt j ((i,x)::more)).length) :=
    funext fun j=> projection_job_record_occupancy q j ((i,x)::more) bound
  rw [tags]
  exact job_bank_scan d i x more order

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankImage -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_bank_image_iff {w base origin d q : ℕ} (c : Config w) (jobs : List (ℕ×ℕ)) :
    HeaderImage c base origin (packedJobBankImage d q jobs) ↔
    ∀ i≤ d,∀ j<4*q+2,readBit c.mem base (origin+i*(4*q+2)+j)=(packedJobRecord q i jobs).testBit j := by
  let width:=4*q+2
  have positive : 0< width := by dsimp [width]; omega
  constructor
  · intro image i live j bit
    have endAt := projection_job_interval_fits q d i live
    have room : i*width+j < (packedJobBankImage d q jobs).length := by
      rw [job_bank_image_size]
      change i*width+j<(d+1)*width
      change i*width+width≤(d+1)*width at endAt
      change j< width at bit
      omega
    rw [Nat.add_assoc,image _ room,projection_job_image_bit d q i j jobs live bit]
    rfl
  · intro rows s occupied
    rw [job_bank_image_size] at occupied
    let i:=s/width
    let j:=s%width
    have live : i≤ d := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr occupied)
    have bit : j< width := Nat.mod_lt _ positive
    have eqn : i*width+j=s := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod s width
    rw [←eqn,←Nat.add_assoc,rows i live j bit,projection_job_image_bit d q i j jobs live bit]
    rfl

theorem popped_bank_image {w base origin d q i x : ℕ} {c e : Config w} (more : List (ℕ×ℕ))
    (old : HeaderImage c base origin (packedJobBankImage d q ((i,x)::more)))
    (bits : ∀ b,readBit e.mem base b =
      if origin+i*(4*q+2)≤ b ∧ b< origin+i*(4*q+2)+(4*q+2) then
        (packedJobRecord q i more).testBit (b-(origin+i*(4*q+2))) else readBit c.mem base b) :
    HeaderImage e base origin (packedJobBankImage d q more) := by
  let width:=4*q+2
  apply (job_bank_image_iff e more).mpr
  intro r live j bit
  rw [bits]
  by_cases same : r=i
  · subst r
    rw [if_pos ⟨Nat.le_add_right _ _,Nat.add_lt_add_left bit _⟩,Nat.add_sub_cancel_left]
  have disjoint : ¬(origin+i*width≤ origin+r*width+j ∧ origin+r*width+j< origin+i*width+width) := by
    rcases lt_or_gt_of_ne same with small|big
    · have order := Nat.mul_le_mul_right width (Nat.succ_le_of_lt small)
      rw [Nat.succ_mul] at order
      change j< width at bit
      omega
    · have order := Nat.mul_le_mul_right width (Nat.succ_le_of_lt big)
      rw [Nat.succ_mul] at order
      omega
  rw [if_neg disjoint,(job_bank_image_iff c _).mp old r live j bit]
  simp [packedJobRecord,jobsAt,same]

end ExactPatternStream.HashProof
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

/- Stage.ProjectionJobChildren -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem children_bank_image {w base origin d q i a b : Nat} {c e : Config w}
    (more : List (Nat×Nat)) (ord : orderedJobs i more)
    (old : HeaderImage c base origin (packedJobBankImage d q more))
    (bits : ∀ j,readBit e.mem base j =
      if origin+(i+1)*(4*q+2) ≤ j ∧ j < origin+(i+1)*(4*q+2)+(4*q+2) then
        (frameDigits q 2 a b 0 0).testBit (j-(origin+(i+1)*(4*q+2))) else readBit c.mem base j) :
    HeaderImage e base origin (packedJobBankImage d q ((i+1,a)::(i+1,b)::more)) := by
  apply (job_bank_image_iff e _).mpr
  intro r live j bit
  rw [bits]
  by_cases eq : r=i+1
  · subst r
    rw [if_pos ⟨Nat.le_add_right _ _,Nat.add_lt_add_left bit _⟩,Nat.add_sub_cancel_left,
      job_record_children q i a b more ord]
  let width := 4*q+2
  have away : ¬(origin+(i+1)*width ≤ origin+r*width+j ∧ origin+r*width+j < origin+(i+1)*width+width) := by
    change j < width at bit
    rcases lt_or_gt_of_ne eq with before|after
    · have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt before)
      rw [Nat.succ_mul] at h
      omega
    · have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt after)
      rw [Nat.succ_mul] at h
      omega
  rw [if_neg away,(job_bank_image_iff c _).mp old r live j bit,job_record_other_depth q i a b r more ord eq]

private theorem lemma92ProjectionJobChildren_child_pair_word {w q a b : Nat} (y z two : BitVec w)
    (yt : y.toNat=a) (zt : z.toNat=b) (tt : two.toNat=2)
    (fa : a < 2^q) (fb : b < 2^q) (field : 4*q+2 ≤ w) :
    (two+((y+(z <<< q)) <<< two.toNat)).toNat=frameDigits q 2 a b 0 0 := by
  have positive : 0 < 2^q := Nat.pow_pos (by decide)
  have fit := Nat.lt_of_lt_of_le (frame_digits_fit q 2 a b 0 0 (by decide) fa fb positive positive)
    (Nat.pow_le_pow_right (by decide) field)
  simp only [frameDigits,Nat.mul_zero,Nat.add_zero] at fit ⊢
  have v : (z <<< q).toNat=2^q*b := by
    rw [BitVec.toNat_shiftLeft,zt,Nat.shiftLeft_eq,Nat.mul_comm b,Nat.mod_eq_of_lt (by omega)]
  have body : (y+(z <<< q)).toNat=a+2^q*b := by rw [BitVec.toNat_add,yt,v,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add,tt,BitVec.toNat_shiftLeft,body, Nat.shiftLeft_eq,show 2^2=4 by decide,
    Nat.mul_comm _ 4,Nat.mod_eq_of_lt (show 4*(a+2^q*b) < 2^w by omega),Nat.mod_eq_of_lt fit]

set_option maxHeartbeats 1000000 in
theorem job_children_args {P : Program} {w q i base origin a b : Nat} (ω : Nat→BitVec w) (c : Config w)
    (code : ∀ j < jobChildrenArgs.length,P[c.pc+j]?=jobChildrenArgs[j]?.map Assignment.instr)
    (word : (c.mem 25).toNat=w) (area : (c.mem 26).toNat=base) (stride : (c.mem 27).toNat=4*q+2)
    (first : (c.mem 28).toNat=a) (second : (c.mem 29).toNat=b) (jobBase : (c.mem 30).toNat=origin)
    (depth : (c.mem 34).toNat=i) (hw : 3 ≤ w) (width : 4*q+2 ≤ w) (fa : a < 2^q) (fb : b < 2^q)
    (cap : origin+(i+1)*(4*q+2) < 2^w) :
    let e:=run P ω c 13
    e.pc=c.pc+13 ∧ (e.mem 1).toNat=origin+(i+1)*(4*q+2) ∧ (e.mem 2).toNat=w ∧
      (e.mem 3).toNat=base ∧ (e.mem 4).toNat=4*q+2 ∧ (e.mem 15).toNat=frameDigits q 2 a b 0 0 ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧ e.written=c.written∪regCells jobChildrenArgs ∧
      ∀ r∉regCells jobChildrenArgs,e.mem r=c.mem r := by
  obtain ⟨pc,mem,ins,outs,coins,writes⟩ := reg_circuit P ω jobChildrenArgs c code
  have limit : 4 < 2^w := Nat.lt_of_lt_of_le (by decide : 4 < 2^3) (Nat.pow_le_pow_right (by decide) hw)
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1 < 2^w by omega)
  let two := (1:BitVec w)+1
  have tt : two.toNat=2 := by dsimp only [two]; rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (show 1+1 < 2^w by omega)]
  have qt : (c.mem 27 >>> two.toNat).toNat=q := by
    rw [BitVec.toNat_ushiftRight,tt,stride,Nat.shiftRight_eq_div_pow]; change (4*q+2)/4=q; omega
  have pair := lemma92ProjectionJobChildren_child_pair_word (c.mem 28) (c.mem 29) two first second tt fa fb width
  have factor : i+1 ≤ (i+1)*(4*q+2) := Nat.le_mul_of_pos_right _ (by omega)
  have ix : (c.mem 30 + (c.mem 34+1)*c.mem 27).toNat=origin+(i+1)*(4*q+2) := by
    rw [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_add,one,depth,stride,jobBase,
      Nat.mod_eq_of_lt (show i+1 < 2^w by omega),Nat.mod_eq_of_lt (show (i+1)*(4*q+2) < 2^w by omega),Nat.mod_eq_of_lt cap]
  have keep (r : Nat) (h : r∉regCells jobChildrenArgs) :
      (run P ω c jobChildrenArgs.length).mem r=c.mem r := by rw [mem]; exact regEval_preserves _ _ _ h
  refine ⟨pc,?_,?_,?_,?_,?_,ins,outs,coins,writes,keep⟩ <;>
    change ((run P ω c jobChildrenArgs.length).mem _).toNat=_ <;> rw [mem] <;>
    simp only [jobChildrenArgs,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update,ite_true,ite_false,dite_true,dite_false,Nat.reduceEqDiff,BitVec.or_self] <;>
    first | exact ix | exact word | exact area | exact stride | simpa only [show ((1:BitVec w)+1)=two from rfl,qt] using pair

theorem store_projection_children {P : Program} {w q i d base origin a b entry : Nat}
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (args : ∀ j < jobChildrenArgs.length,P[entry+j]?=jobChildrenArgs[j]?.map Assignment.instr)
    (put : ∀ j < putFieldCode.length,P[entry+13+j]?=putFieldCode[j]?)
    (more : List (Nat×Nat)) (ord : orderedJobs i more) (inner : i < d)
    (old : HeaderImage c base origin (packedJobBankImage d q more))
    (word : (c.mem 25).toNat=w) (area : (c.mem 26).toNat=base) (stride : (c.mem 27).toNat=4*q+2)
    (first : (c.mem 28).toNat=a) (second : (c.mem 29).toNat=b) (jobBase : (c.mem 30).toNat=origin)
    (depth : (c.mem 34).toNat=i) (hw : 3 ≤ w) (width : 4*q+2 ≤ w) (fa : a < 2^q) (fb : b < 2^q)
    (safe : 38 ≤ base) :
    let off := origin+(i+1)*(4*q+2)
    off < 2^w → base+off/w+1 < 2^w →
    let e:=run P ω c 39
    e.pc=entry+39 ∧ HeaderImage e base origin (packedJobBankImage d q ((i+1,a)::(i+1,b)::more)) ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      (∀ j, readBit e.mem base j=
        if off ≤ j ∧ j < off+(4*q+2) then (frameDigits q 2 a b 0 0).testBit (j-off) else readBit c.mem base j) ∧
      (∀ r,16 ≤ r → r < base → e.mem r=c.mem r) ∧
      ∀ clock ≤ 39,(run P ω c clock).written ⊆ c.written ∪ putFieldCells base off w := by
  intro off cap address e
  obtain ⟨argsPC,ix,ww,ar,fw,payload,ins,outs,coins,writes,regs⟩ :=
    job_children_args ω c (by rw [pc]; exact args) word area stride first second jobBase depth hw width fa fb cap
  let s:=run P ω c 13
  have small : regCells jobChildrenArgs⊆Finset.range 16 := by decide
  have heap (j : Nat) : readBit s.mem base j=readBit c.mem base j := by
    unfold readBit
    rw [regs]
    exact fun h => (Nat.not_lt_of_ge ((by omega : 16 ≤ base).trans (Nat.le_add_right _ _)))
      (Finset.mem_range.mp (small h))
  have loc : s.pc=entry+13 := argsPC.trans (congrArg (·+13) pc)
  obtain ⟨done,ins',outs',coins',bits,keep,used⟩ :=
    inline_packed_field_store put ω s loc (by omega) width ix ww ar fw (by omega) address
  have eq : e=run P ω s 26 := run_add P ω c 13 26
  have actual (j : Nat) : readBit e.mem base j=if off ≤ j ∧ j < off+(4*q+2)
      then (frameDigits q 2 a b 0 0).testBit (j-off) else readBit c.mem base j := by
    rw [eq,bits]
    split
    · change (s.mem 15).toNat.testBit _=_
      rw [show (s.mem 15).toNat=frameDigits q 2 a b 0 0 from payload]
    · exact heap j
  have bound : s.written⊆c.written∪putFieldCells base off w := by
    rw [show s.written=c.written∪regCells jobChildrenArgs from writes]
    exact Finset.union_subset_union_right (small.trans (by
      intro r hr
      simp only [putFieldCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl hr))
  refine ⟨eq ▸ done,children_bank_image more ord old actual,eq ▸ ins'.trans ins,eq ▸ outs'.trans outs,
    eq ▸ coins'.trans coins,actual,?_,?_⟩
  · intro r lo hi
    rw [eq,keep]
    · exact regs r (fun h=> Nat.not_lt_of_ge lo (Finset.mem_range.mp (small h)))
    · change r∉putFieldCells base off w
      have ge := Nat.le_add_right base (off/w)
      simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
      omega
  · intro clock h
    have last := (used 26 le_rfl).trans (Finset.union_subset bound Finset.subset_union_right)
    apply (run_written_mono P ω c h).trans
    exact eq ▸ last

end ExactPatternStream.HashProof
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

/- Stage.ProjectionJobTagRead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem read_job_occupancy {P : Program} {w q d i base origin entry : ℕ}
    (setup : ∀ j<5,P[entry+j]?=jobTagArgs[j]?.map Assignment.instr)
    (load : ∀ j<16,P[entry+5+j]?=getFieldCode[j]?) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=entry) (jobs : List (ℕ×ℕ)) (bounded : boundedJobs jobs)
    (image : HeaderImage c base origin (packedJobBankImage d q jobs)) (live : i≤ d)
    (cursor : (c.mem 30).toNat=origin+i*(4*q+2)) (word : (c.mem 21).toNat=w)
    (area : (c.mem 22).toNat=base) (hw : 3≤ w) (safe : 31≤ base)
    (cap : base+(origin+i*(4*q+2))/w+1<2^w) :
    let z:=run P ω c 21
    z.pc=entry+21 ∧ (z.mem 7).toNat=(jobsAt i jobs).length ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j,11≤ j → z.mem j=c.mem j) ∧
    ∀ t≤21,(run P ω c t).written ⊆ c.written ∪ Finset.range 11 := by
  let off:=origin+i*(4*q+2)
  let a:=run P ω c 5
  obtain ⟨loc,mem,inA,outA,coinA,wrA⟩:=reg_circuit P ω jobTagArgs c (by rw [pc]; exact setup)
  have pcA : a.pc=entry+5 := loc.trans (congrArg (·+5) pc)
  change a.mem=regEval jobTagArgs c.mem at mem
  have small : 2<2^w := (by decide : 2<2^3).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have abi : (a.mem 1).toNat=off ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=2 := by
    rw [mem]
    simp [jobTagArgs,regEval,Assignment.apply,RegOp.eval,off,cursor,word,area,
      BitVec.toNat_add,BitVec.toNat_one (by omega : 0< w),Nat.mod_eq_of_lt small]
  have keepA (j : ℕ) (lo : 4< j) : a.mem j=c.mem j := by
    rw [mem]
    simp [jobTagArgs,regEval,Assignment.apply,Function.update_of_ne,show j≠1 by omega,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega]
  obtain ⟨finish,ins,outs,coins,bits,frame,used⟩:=inline_packed_field_read load ω a pcA
    (by omega) (by omega : 2≤ w) abi.1 abi.2.1 abi.2.2.1 abi.2.2.2 (by omega) cap
  let recWord:=packedJobRecord q i jobs
  have row := (job_bank_image_iff c _).mp image i live
  have slot : SlotsAt a.mem base off 2 [recWord%4] := by
    refine ⟨?_,trivial⟩
    intro j bit
    have heap : readBit a.mem base (off+j)=readBit c.mem base (off+j) := by
      unfold readBit
      rw [keepA _ ((show 4< base by omega).trans_le (Nat.le_add_right _ _))]
    rw [heap,row j (by omega)]
    change recWord.testBit j=(recWord%2^2).testBit j
    rw [Nat.testBit_mod_two_pow recWord 2 j,decide_eq_true bit,Bool.true_and]
  have result := slot_read_exact [] slot (Nat.mod_lt _ (by decide)) _ bits
  have val : ((run P ω a 16).mem 7).toNat=(jobsAt i jobs).length := by
    rw [result,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    · exact projection_job_record_occupancy q i jobs bounded
    · exact (Nat.mod_lt _ (by decide : 0<4)).trans_le
        (show 4≤2^w from (by decide : 4≤2^3).trans (Nat.pow_le_pow_right (by decide) hw))
  have reg : getFieldCells⊆Finset.range 11 := by decide
  have start : a.written⊆c.written∪Finset.range 11 := by
    change (run P ω c jobTagArgs.length).written⊆_
    rw [wrA]
    exact Finset.union_subset_union_right (by decide)
  have last := (used 16 le_rfl).trans (Finset.union_subset start (reg.trans Finset.subset_union_right))
  have eqn : run P ω c 21=run P ω a 16 := run_add P ω c 5 16
  dsimp only
  rw [eqn]
  refine ⟨finish,val,ins.trans inA,outs.trans outA,coins.trans coinA,?_,?_⟩
  · intro j hi
    exact (frame j (fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp (reg h)))).trans (keepA _ (by omega))
  · intro t ht
    exact (run_written_mono P ω c ht).trans (by rw [eqn]; exact last)

end ExactPatternStream.HashProof
end

/- Stage.CounterSlotDispatchRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem inline_slot_dispatch {Q : Program} {entry vacant w : ℕ}
    (code : ∀ j < 5,Q[entry+j]?=(slotDispatchCode vacant)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry) (hw : 0 < w)
    (bound : 2*(c.mem 7).toNat < 2^w) :
    let d := run Q ω c 5
    d.pc=(if c.mem 7=0 then vacant else entry+5) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 20=c.mem 7 ∧ d.mem 5=c.mem 28 ∧ d.mem 8=1 ∧
    (∀ i∉regCells slotDispatchOps,d.mem i=c.mem i) ∧
    ∀ s ≤ 5,(run Q ω c s).written⊆c.written∪regCells slotDispatchOps := by
  let a := run Q ω c 4
  have setup : ∀ j < slotDispatchOps.length,Q[c.pc+j]? = slotDispatchOps[j]?.map Assignment.instr := by
    intro j hj
    rw [loc,code j (by change j < 4 at hj; omega),slotDispatchCode,
      List.getElem?_append_left (by simpa using hj),List.getElem?_map]
  obtain ⟨aLoc,aMem,inp,out,cur,writes⟩ := reg_circuit Q ω slotDispatchOps c setup
  have address : a.pc=entry+4 := aLoc.trans (congrArg (·+4) loc)
  change a.mem=regEval slotDispatchOps c.mem at aMem
  have branch : Q[a.pc]?=some (.bltz 14 vacant) := by
    rw [address,code 4 (by decide)]
    rfl
  have test : (a.mem 14).msb=decide (c.mem 7=0) := by
    rw [aMem]
    have h := header_zero_test hw (c.mem 7) bound
    have zero : (c.mem 7).toNat=0 ↔ c.mem 7=(0 : BitVec w) := by
      exact (BitVec.toNat_eq (x:=c.mem 7) (y:=0)).symm
    simp only [zero] at h
    simpa [slotDispatchOps,regEval,Assignment.apply,RegOp.eval] using h
  let d : Config w := {a with pc:=if c.mem 7=0 then vacant else entry+5}
  have final : step Q ω a=d := by
    rw [step,branch]
    change (if (a.mem 14).msb then {a with pc:=vacant} else {a with pc:=a.pc+1})=d
    rw [test,address]
    by_cases hz : c.mem 7=(0 : BitVec w)
    · rw [decide_eq_true hz]; simp only [d,if_pos hz]; rfl
    · rw [decide_eq_false hz]; simp only [d,if_neg hz]; rfl
  have runEq : run Q ω c 5=d := by
    change run Q ω c (4+1)=d
    rw [run_succ]
    exact final
  have keep (i : ℕ) (outside : i∉regCells slotDispatchOps) : a.mem i=c.mem i := by
    have apart : i≠8 ∧ i≠20 ∧ i≠5 ∧ i≠14 := by
      simpa [regCells,slotDispatchOps,and_assoc] using outside
    obtain ⟨h8,h20,h5,h14⟩ := apart
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,Function.update_of_ne,h8,h20,h5,h14]
  dsimp only
  rw [runEq]
  refine ⟨rfl,inp,out,cur,?_,?_,?_,keep,?_⟩
  · change a.mem 20=c.mem 7
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 5=c.mem 28
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 8=1
    rw [aMem]
    rfl
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [runEq]
    exact writes.le

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingControl -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_pad_test {Q : Program} {w entry done n : ℕ}
    (code : ∀ j < 4,Q[entry+j]?=(stackPadTest done)[j]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry) (hw : 0 < w)
    (num : (c.mem 34).toNat=n) (bound : 2*n < 2^w) :
    let d := run Q ω c (if n=0 then 3 else 4)
    d.pc=(if n=0 then done else entry+4) ∧
    (d.mem 32).toNat=1 ∧ (d.mem 34).toNat=n-1 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i∉({32,34,35}:Finset ℕ),d.mem i=c.mem i) ∧
    d.written ⊆ c.written∪{32,34,35} := by
  let a := c.assign 32 1
  let b := a.assign 35 (c.mem 34-1)
  have e0 : step Q ω c=a := by
    have h : Q[entry]?=some (.one 32) := code 0 (by decide)
    rw [step,pc,h]
  have pcA : a.pc=entry+1 := by simp [a,Config.assign,pc]
  have e1 : step Q ω a=b := by
    have h : Q[entry+1]?=some (.sub 35 34 32) := code 1 (by decide)
    rw [step,pcA,h]
    rfl
  have pcB : b.pc=entry+2 := by simp [b,Config.assign,pcA]
  have guard : (b.mem 35).msb=decide (n=0) := by
    have h := header_zero_test hw (c.mem 34) (by rwa [num])
    simpa only [b,Config.assign,Function.update_self,num] using h
  have run2 : run Q ω c 2=b := by
    change run Q ω c (0+1+1)=b
    rw [run_succ,run_succ,run_zero,e0,e1]
  have test := code 2 (by decide)
  change Q[entry+2]?=some (.bltz 35 done) at test
  have finish (d : Config w) (mem : ∀ i∉({32,34,35}:Finset ℕ), d.mem i=c.mem i)
      (writes : d.written ⊆ c.written∪{32,34,35}) :
      (∀ i∉({32,34,35}:Finset ℕ), d.mem i=c.mem i) ∧ d.written⊆c.written∪{32,34,35} :=
    ⟨mem,writes⟩
  by_cases zero : n=0
  · have ran : run Q ω c 3={b with pc:=done} := by
      change run Q ω c (2+1)=_
      rw [run_succ,run2,step,pcB,test]
      simp [guard,zero]
    simp only [if_pos zero,ran]
    refine ⟨by trivial,BitVec.toNat_one hw,?_,rfl,rfl,rfl,?_⟩
    · change (c.mem 34).toNat=n-1
      simpa only [zero,Nat.zero_sub] using num
    apply finish
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [a,b,Config.assign,Function.update_of_ne,hi.1,hi.2.2]
    · change insert 35 (insert 32 c.written) ⊆ _
      simp [Finset.insert_subset_iff]
      exact (Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
  · let u : Config w := {b with pc:=entry+3}
    have ran : run Q ω c 3=u := by
      change run Q ω c (2+1)=_
      rw [run_succ,run2,step,pcB,test]
      simp [guard,zero,u,pcB]
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    have sub : (c.mem 34-1).toNat=n-1 := by
      have le : (1:BitVec w) ≤ c.mem 34 := by
        rw [BitVec.le_def,one,num]
        omega
      rw [BitVec.toNat_sub_of_le le,one,num]
    have e3 : step Q ω u=u.assign 34 (c.mem 34-1) := by
      have h : Q[entry+3]?=some (.bor 34 35 35) := code 3 (by decide)
      rw [step,show u.pc=entry+3 from rfl,h]
      simp [u,b,Config.assign]
    have final : run Q ω c 4=u.assign 34 (c.mem 34-1) := by
      change run Q ω c (3+1)=_
      rw [run_succ,ran,e3]
    simp only [if_neg zero,final]
    refine ⟨rfl,BitVec.toNat_one hw,sub,rfl,rfl,rfl,?_⟩
    apply finish
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [u,b,a,Config.assign,Function.update_of_ne,hi.1,hi.2.1,hi.2.2]
    · change insert 34 (insert 35 (insert 32 c.written)) ⊆ _
      simp [Finset.insert_subset_iff]
      exact (Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))

end ExactPatternStream.CounterProof
end

/- Stage.ProjectionJobScanCode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_scan_return {P : Program} {w ret : ℕ} (ω : ℕ→BitVec w) (c : Config w)
    (op : Assignment) (atOp : P[c.pc]?=some op.instr) (atJump : P[c.pc+1]?=some (.jmp ret)) :
    run P ω c 2={c.assign op.dst (op.op.eval (c.mem op.left) (c.mem op.right)) with pc:=ret} := by
  let a:=c.assign op.dst (op.op.eval (c.mem op.left) (c.mem op.right))
  have first : step P ω c=a := by
    obtain ⟨o,d,l,r⟩:=op
    cases o <;> simp [a,step,atOp,Assignment.instr,RegOp.eval]
  change run P ω c ((0+1)+1)=_
  rw [run_succ,run_succ,run_zero,first,step,show a.pc=c.pc+1 from rfl,atJump]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobScanCycle -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem JobScanFrame.trans {w : ℕ} {a b c : Config w} (first : JobScanFrame a b)
    (second : JobScanFrame b c) : JobScanFrame a c :=
  ⟨second.input.trans first.input,second.output.trans first.output,second.coins.trans first.coins,
   fun i hi=>(second.keep i hi).trans (first.keep i hi),second.used.trans
     (Finset.union_subset first.used Finset.subset_union_right)⟩

theorem job_scan_frame_of {w : ℕ} {a b : Config w} {region : Finset ℕ} (small : region⊆jobScanCells)
    (inp : b.input=a.input) (out : b.output=a.output) (coin : b.coinPos=a.coinPos)
    (keep : ∀ i∉region,b.mem i=a.mem i) (used : b.written⊆a.written∪region) : JobScanFrame a b :=
  ⟨inp,out,coin,fun j hj=> keep j (fun h=> hj (small h)),used.trans (Finset.union_subset_union_right small)⟩

theorem JobScanFrame.image {w base origin : ℕ} {a b : Config w} {bits : List Bool}
    (frame : JobScanFrame a b) (safe : 36≤ base) (old : HeaderImage a base origin bits) :
    HeaderImage b base origin bits := by
  intro j bound
  apply Eq.trans _ (old j bound)
  unfold readBit
  rw [frame.keep]
  have high := safe.trans (Nat.le_add_right base ((origin+j)/w))
  have lim : jobScanCells⊆Finset.range 36 := by decide
  exact fun h=> Nat.not_lt_of_ge high (Finset.mem_range.mp (lim h))

private theorem lemma92ProjectionJobScanCycle_tail_frame {w : ℕ} (a : Config w) (op : Assignment) (ret : ℕ)
    (scratch : op.dst∈jobScanCells) :
    JobScanFrame a {a.assign op.dst (op.op.eval (a.mem op.left) (a.mem op.right)) with pc:=ret} := by
  refine ⟨rfl,rfl,rfl,fun i hi=> Function.update_of_ne (show i≠op.dst from fun e=> hi (e.symm ▸ scratch)) _ _,?_⟩
  exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ scratch,Finset.subset_union_left⟩

set_option maxHeartbeats 500000 in

theorem job_scan_iteration {P : Program} {w q d n base origin entry hit miss : ℕ}
    (site : JobScanAt P entry hit miss) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (jobs : List (ℕ×ℕ)) (bounded : boundedJobs jobs) (live : n≤ d)
    (image : HeaderImage c base origin (packedJobBankImage d q jobs))
    (count : (c.mem 34).toNat=n+1) (cursor : (c.mem 30).toNat=origin+n*(4*q+2))
    (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base) (stride : (c.mem 23).toNat=4*q+2)
    (hw : 3≤ w) (safe : 36≤ base) (countFit : 2*(n+1)<2^w)
    (cap : base+(origin+n*(4*q+2))/w+1<2^w) :
    let z:=run P ω c 32
    let empty:=(jobsAt n jobs).length=0
    z.pc=(if empty then entry else hit) ∧ (z.mem 34).toNat=n ∧
    (¬empty → (z.mem 20).toNat=origin+n*(4*q+2)) ∧
    (empty → 0< n → (z.mem 30).toNat=origin+(n-1)*(4*q+2)) ∧ JobScanFrame c z := by
  let a:=run P ω c 4
  have left : n+1≠0 := by omega
  obtain ⟨locA,_,cntA,inA,outA,coinA,keepA,usedA⟩:=stack_pad_test site.count ω c pc (by omega) count countFit
  simp only [left,if_false,Nat.add_sub_cancel] at locA cntA inA outA coinA keepA usedA
  have frameA : JobScanFrame c a := job_scan_frame_of (by decide) inA outA coinA keepA usedA
  have aVal (j : ℕ) (hj : j∉({32,34,35}:Finset ℕ)) : (a.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (keepA j hj)
  let b:=run P ω a 21
  obtain ⟨locB,tag,inB,outB,coinB,keepB,usedB⟩:=read_job_occupancy site.args site.read ω a locA
    jobs bounded (frameA.image safe image) live ((aVal 30 (by decide)).trans cursor)
    ((aVal 21 (by decide)).trans word) ((aVal 22 (by decide)).trans area) hw (by omega) cap
  have frameB : JobScanFrame a b := job_scan_frame_of (by decide : Finset.range 11⊆jobScanCells)
    inB outB coinB (fun j hj=> keepB j (by simpa using hj)) (usedB 21 le_rfl)
  have numeric : 2*(b.mem 7).toNat<2^w := by
    change (b.mem 7).toNat=(jobsAt n jobs).length at tag
    have limit := bounded n
    have p : 8≤2^w := (show 8=2^3 from rfl) ▸ (Nat.pow_le_pow_right (by decide) hw)
    omega
  let y:=run P ω b 5
  obtain ⟨locY,inY,outY,coinY,_,_,_,keepY,usedY⟩:=inline_slot_dispatch site.tag ω b locB (by omega) numeric
  have frameY : JobScanFrame b y := job_scan_frame_of
    (by decide : regCells slotDispatchOps⊆jobScanCells) inY outY coinY keepY (usedY 5 le_rfl)
  have earlier := (frameA.trans frameB).trans frameY
  have protect (j : ℕ) (high : 11≤ j) (away : j∉regCells slotDispatchOps) : y.mem j=a.mem j :=
    (keepY j away).trans (keepB j high)
  have cnt : (y.mem 34).toNat=n := (congrArg BitVec.toNat (protect 34 (by decide) (by decide))).trans cntA
  have off : (y.mem 30).toNat=origin+n*(4*q+2) :=
    (congrArg BitVec.toNat (protect 30 (by decide) (by decide))).trans ((aVal 30 (by decide)).trans cursor)
  have str : (y.mem 23).toNat=4*q+2 := (congrArg BitVec.toNat (protect 23 (by decide) (by decide))).trans
    ((aVal 23 (by decide)).trans stride)
  have eqn : run P ω c 32=run P ω y 2 := by change run P ω c (((4+21)+5)+2)=_; rw [run_add,run_add,run_add]
  dsimp only
  rw [eqn]
  by_cases zero : (jobsAt n jobs).length=0
  · have tag0 : b.mem 7=0 := BitVec.eq_of_toNat_eq (tag.trans zero)
    have loc : y.pc=entry+32 := by simpa only [tag0,if_true] using locY
    let op : Assignment:=⟨.sub,30,30,23⟩
    rw [job_scan_return ω y op (by rw [loc]; exact site.down) (by rw [loc]; exact site.back)]
    refine ⟨by simp [zero],by simpa [Config.assign,op] using cnt,by simp [zero],?_,
      earlier.trans (lemma92ProjectionJobScanCycle_tail_frame _ _ _ (by decide))⟩
    intro _ pos
    have decomp : n=(n-1)+1 := by omega
    have shift : origin+n*(4*q+2) = origin+(n-1)*(4*q+2)+(4*q+2) := by
      conv_lhs => rw [decomp,Nat.succ_mul]
      omega
    change ((y.mem 30)-(y.mem 23)).toNat=_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,off,str,shift]; omega),off,str,shift,Nat.add_sub_cancel]
  · have tag0 : b.mem 7≠0 := fun eq=> zero (tag.symm.trans (congrArg BitVec.toNat eq))
    have loc : y.pc=entry+30 := by simpa only [if_neg tag0] using locY
    let op : Assignment:=⟨.or,20,30,30⟩
    rw [job_scan_return ω y op (by rw [loc]; exact site.save) (by rw [loc]; exact site.found)]
    exact ⟨by simp [zero],by simpa [Config.assign,op] using cnt,fun _=> by simpa [Config.assign,op,RegOp.eval] using off,
      fun h _=>(zero h).elim,earlier.trans (lemma92ProjectionJobScanCycle_tail_frame _ _ _ (by decide))⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobScan -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

private theorem lemma92ProjectionJobScan_selected_job_succ (jobs : List (ℕ×ℕ)) (n : ℕ) :
    lemma92ProjectionJobScan_selectedJob jobs (n+1)=if (jobsAt n jobs).length=0 then lemma92ProjectionJobScan_selectedJob jobs n else some n := by
  cases n <;> rfl

private theorem lemma92ProjectionJobScan_scan_prefix {P : Program} {w q d base origin entry hit miss : ℕ}
    (site : JobScanAt P entry hit miss) (ω : ℕ→BitVec w) (jobs : List (ℕ×ℕ))
    (bounded : boundedJobs jobs) (hw : 3≤ w) (safe : 36≤ base)
    (cap : base+(origin+d*(4*q+2))/w+1<2^w) (p : ℕ) (live : p≤ d+1) (fit : 2*p<2^w)
    (c : Config w) (pc : c.pc=entry) (image : HeaderImage c base origin (packedJobBankImage d q jobs))
    (left : (c.mem 34).toNat=p) (ptr : ∀ n,p=n+1 → (c.mem 30).toNat=origin+n*(4*q+2))
    (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base) (stride : (c.mem 23).toNat=4*q+2) :
    ∃ t,let z:=run P ω c t
      lemma92ProjectionJobScan_ScanResult z hit miss origin (4*q+2) (lemma92ProjectionJobScan_selectedJob jobs p) ∧ JobScanFrame c z := by
  induction p generalizing c with
  | zero =>
    obtain ⟨loc,_,_,ins,outs,coins,keep,used⟩:=stack_pad_test site.count ω c pc (by omega) left fit
    simp only [if_true] at loc ins outs coins keep used
    exact ⟨3,loc,job_scan_frame_of (by decide) ins outs coins keep used⟩
  | succ n ih =>
    have inside : n≤ d := by omega
    have bound : base+(origin+n*(4*q+2))/w+1<2^w := by
      have small := Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right (4*q+2) inside) origin) (c:=w)
      exact (Nat.succ_le_succ (Nat.add_le_add_left small base)).trans_lt cap
    obtain ⟨loc,cnt,found,down,frame⟩:=job_scan_iteration site ω c pc jobs bounded inside image left
      (ptr n rfl) word area stride hw safe fit bound
    let a:=run P ω c 32
    by_cases empty : (jobsAt n jobs).length=0
    · rw [if_pos empty] at loc
      have atNext (j : ℕ) (h : n=j+1) : (a.mem 30).toNat=origin+j*(4*q+2) := by
        simpa only [h,Nat.add_sub_cancel] using down empty (by omega)
      have same (j : ℕ) (h : j∉jobScanCells) : (a.mem j).toNat=(c.mem j).toNat :=
        congrArg BitVec.toNat (frame.keep j h)
      obtain ⟨t,reached,more⟩:=ih (by omega) (by omega) a loc (frame.image safe image) cnt atNext
        ((same 21 (by decide)).trans word) ((same 22 (by decide)).trans area) ((same 23 (by decide)).trans stride)
      refine ⟨32+t,?_⟩
      dsimp only
      rw [run_add,lemma92ProjectionJobScan_selected_job_succ,if_pos empty]
      exact ⟨reached,frame.trans more⟩
    · rw [if_neg empty] at loc
      refine ⟨32,?_⟩
      dsimp only
      rw [lemma92ProjectionJobScan_selected_job_succ,if_neg empty]
      exact ⟨⟨loc,found empty,cnt⟩,frame⟩

theorem run_projection_job_scan {P : Program} {w q d base origin entry hit miss : ℕ}
    (site : JobScanAt P entry hit miss) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (jobs : List (ℕ×ℕ)) (bounded : boundedJobs jobs)
    (image : HeaderImage c base origin (packedJobBankImage d q jobs))
    (count : (c.mem 34).toNat=d+1) (cursor : (c.mem 30).toNat=origin+d*(4*q+2))
    (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base) (stride : (c.mem 23).toNat=4*q+2)
    (hw : 3≤ w) (safe : 36≤ base) (fit : 2*(d+1)<2^w) (cap : base+(origin+d*(4*q+2))/w+1<2^w) :
    ∃ t,let z:=run P ω c t
      (match findJobDepth (fun j=> packedJobRecord q j jobs%4) d with
       | none=> z.pc=miss
       | some i=> z.pc=hit ∧ (z.mem 20).toNat=origin+i*(4*q+2) ∧ (z.mem 34).toNat=i) ∧
      JobScanFrame c z ∧ ∀ u≤ t,(run P ω c u).written ⊆ c.written∪jobScanCells := by
  obtain ⟨t,result,frame⟩:=lemma92ProjectionJobScan_scan_prefix site ω jobs bounded hw safe cap (d+1) le_rfl fit c pc image count
    (fun n h=> by simpa only [Nat.succ.inj h] using cursor) word area stride
  have tags : (fun j=> packedJobRecord q j jobs%4)=(fun j=>(jobsAt j jobs).length) :=
    funext fun j=> projection_job_record_occupancy q j jobs bounded
  refine ⟨t,?_,frame,fun u hu=>(run_written_mono P ω c hu).trans frame.used⟩
  rw [tags]
  exact result

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobSearchABI -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem enter_job_search {P : Program} {w origin d width : ℕ} (ω : ℕ→BitVec w) (c : Config w)
    (site : ∀ j<6,P[c.pc+j]?=jobSearchEnter[j]?.map Assignment.instr) (hw : 0< w)
    (org : (c.mem 30).toNat=origin) (dep : (c.mem 17).toNat=d) (stride : (c.mem 23).toNat=width)
    (endFit : origin+d*width<2^w) (countFit : d+1<2^w) :
    let a:=run P ω c 6
    a.pc=c.pc+6 ∧ a.mem 18=c.mem 32 ∧ a.mem 29=c.mem 30 ∧
    (a.mem 30).toNat=origin+d*width ∧ (a.mem 34).toNat=d+1 ∧
    a.input=c.input ∧ a.output=c.output ∧ a.coinPos=c.coinPos ∧
    (∀ j∉({18,20,29,30,34}:Finset ℕ),a.mem j=c.mem j) ∧ a.written=c.written∪{18,20,29,30,34} := by
  obtain ⟨pc,mem,ins,outs,coin,writes⟩:=reg_circuit P ω jobSearchEnter c site
  let a:=run P ω c 6
  change a.mem=regEval jobSearchEnter c.mem at mem
  have src : a.mem 18=c.mem 32 ∧ a.mem 29=c.mem 30 ∧
      (a.mem 30).toNat=origin+d*width ∧ (a.mem 34).toNat=d+1 := by
    rw [mem]
    simp [jobSearchEnter,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,BitVec.toNat_mul,
      org,dep,stride,BitVec.toNat_one hw,Nat.mod_eq_of_lt endFit,
      Nat.mod_eq_of_lt ((Nat.le_add_left _ origin).trans_lt endFit),Nat.one_add,Nat.mod_eq_of_lt countFit]
  refine ⟨pc,src.1,src.2.1,src.2.2.1,src.2.2.2,ins,outs,coin,?_,?_⟩
  · intro j away
    change a.mem j=c.mem j
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at away
    simp [jobSearchEnter,regEval,Assignment.apply,Function.update_of_ne,away.1,away.2.1,away.2.2.1,
      away.2.2.2.1,away.2.2.2.2]
  · exact writes.trans (congrArg (c.written∪·) (show regCells jobSearchEnter={18,20,29,30,34} by decide))

theorem exit_job_search {P : Program} {w entry dst : ℕ} (site : JobSearchExitAt P entry dst)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry) :
    let z:=run P ω c 3
    z.pc=dst ∧ z.mem 30=c.mem 29 ∧ z.mem 32=c.mem 18 ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j,j≠30 → j≠32 → z.mem j=c.mem j) ∧ z.written=c.written∪{30,32} := by
  let a:=run P ω c 2
  obtain ⟨loc,mem,ins,outs,coin,writes⟩:=reg_circuit P ω jobSearchRestore c (by rw [pc]; exact site.args)
  have next : a.pc=entry+2 := loc.trans (congrArg (·+2) pc)
  have endAt : run P ω c 3={a with pc:=dst} := by
    change run P ω c (2+1)=_
    rw [run_succ,step,show (run P ω c 2).pc=entry+2 from next,site.jump]
  change a.mem=regEval jobSearchRestore c.mem at mem
  dsimp only
  rw [endAt]
  refine ⟨rfl,?_,?_,ins,outs,coin,?_,?_⟩
  · change a.mem 30=_
    rw [mem]; simp [jobSearchRestore,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 32=_
    rw [mem]; simp [jobSearchRestore,regEval,Assignment.apply,RegOp.eval]
  · intro j h1 h2
    change a.mem j=_
    rw [mem]; simp [jobSearchRestore,regEval,Assignment.apply,Function.update_of_ne,h1,h2]
  · exact writes.trans (congrArg (c.written∪·) (show regCells jobSearchRestore={30,32} by decide))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobSearch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem search_job_bank {P : Program} {w q d base origin entry hit miss : ℕ}
    (site : JobSearchAt P entry hit miss) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (jobs : List (ℕ×ℕ)) (bounded : boundedJobs jobs)
    (image : HeaderImage c base origin (packedJobBankImage d q jobs))
    (depth : (c.mem 17).toNat=d) (org : (c.mem 30).toNat=origin) (word : (c.mem 21).toNat=w)
    (area : (c.mem 22).toNat=base) (stride : (c.mem 23).toNat=4*q+2) (hw : 3≤ w) (safe : 36≤ base)
    (fit : 2*(d+1)<2^w) (endFit : origin+d*(4*q+2)<2^w) (cap : base+(origin+d*(4*q+2))/w+1<2^w) :
    let selected:=findJobDepth (fun j=> packedJobRecord q j jobs%4) d
    ∃ t,let z:=run P ω c t
      z.pc=(if selected.isSome then hit else miss) ∧
      (∀ i,selected=some i → (z.mem 20).toNat=origin+i*(4*q+2) ∧ (z.mem 34).toNat=i) ∧
      z.mem 30=c.mem 30 ∧ z.mem 32=c.mem 32 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ j∉jobSearchCells,z.mem j=c.mem j) ∧
      ∀ u≤ t,(run P ω c u).written ⊆ c.written∪jobSearchCells := by
  intro selected
  let a:=run P ω c 6
  obtain ⟨atA,saveP,saveO,ptr,count,inA,outA,coinA,keepA,wrA⟩:=enter_job_search ω c
    (by rw [pc]; exact site.enter) (by omega) org depth stride endFit (by omega)
  have extent : jobSearchCells⊆Finset.range 36 := by decide
  have small : ({18,20,29,30,34}:Finset ℕ)⊆jobSearchCells := by decide
  have sig (j : ℕ) (h : j∉({18,20,29,30,34}:Finset ℕ)) : (a.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (keepA j h)
  have old : HeaderImage a base origin (packedJobBankImage d q jobs) := by
    intro j h
    apply Eq.trans _ (image j h)
    unfold readBit
    rw [keepA]
    exact fun mem=> Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _)) (Finset.mem_range.mp (extent (small mem)))
  obtain ⟨n,whereB,frame,_⟩:=run_projection_job_scan site.scan ω a (atA.trans (congrArg (·+6) pc))
    jobs bounded old count ptr ((sig 21 (by decide)).trans word) ((sig 22 (by decide)).trans area)
    ((sig 23 (by decide)).trans stride) hw safe fit cap
  let b:=run P ω a n
  let exitPC:=if selected.isSome then entry+40 else entry+43
  let destination:=if selected.isSome then hit else miss
  change (match selected with | none=> b.pc=entry+43 | some i=> b.pc=entry+40 ∧
    (b.mem 20).toNat=origin+i*(4*q+2) ∧ (b.mem 34).toNat=i) at whereB
  have loc : b.pc=exitPC := by cases h : selected <;> rw [h] at whereB <;> simp_all [exitPC]
  have selectedAt (i : ℕ) (h : selected=some i) : (b.mem 20).toNat=origin+i*(4*q+2) ∧ (b.mem 34).toNat=i := by
    rw [h] at whereB
    exact whereB.2
  have code : JobSearchExitAt P exitPC destination := by
    cases h : selected with
    | none => simpa [exitPC,destination,h] using site.empty
    | some i => simpa [exitPC,destination,h] using site.found
  obtain ⟨endAt,newO,newP,ins,outs,coins,keep,used⟩:=exit_job_search code ω b loc
  have inc : jobScanCells⊆jobSearchCells := (Finset.subset_insert 29 _).trans (Finset.subset_insert 18 _)
  have usedA : a.written⊆c.written∪jobSearchCells := by
    change (run P ω c 6).written ⊆ _
    rw [wrA]; exact Finset.union_subset_union_right small
  have usedB := frame.used.trans (Finset.union_subset usedA (inc.trans Finset.subset_union_right))
  have charge : (run P ω b 3).written⊆c.written∪jobSearchCells := by
    rw [used]
    exact Finset.union_subset usedB ((by decide : ({30,32}:Finset ℕ)⊆jobSearchCells).trans Finset.subset_union_right)
  have eqRun : run P ω c ((6+n)+3)=run P ω b 3 := by rw [run_add,run_add]
  refine ⟨(6+n)+3,?_⟩
  dsimp only
  rw [eqRun]
  refine ⟨endAt,?_,newO.trans ((frame.keep 29 (by decide)).trans saveO),newP.trans ((frame.keep 18 (by decide)).trans saveP),
    ins.trans (frame.input.trans inA),outs.trans (frame.output.trans outA),coins.trans (frame.coins.trans coinA),?_,?_⟩
  · intro i h
    rw [keep 20 (by decide) (by decide),keep 34 (by decide) (by decide)]
    exact selectedAt i h
  · intro j hj
    have away (k : ℕ) (hk : k∈jobSearchCells) : j≠k := fun e=> hj (e.symm ▸ hk)
    exact (keep j (away 30 (by decide)) (away 32 (by decide))).trans
      ((frame.keep j (fun mem=> hj (inc mem))).trans (keepA j (fun mem=> hj (small mem))))
  · intro u hu
    exact (run_written_mono P ω c hu).trans (by rw [eqRun]; exact charge)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobRecordWords -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionJobRecordWords_pop_digits (w q tag a b : Nat) (word shift : BitVec w)
    (hw : 3≤ w) (width : 4*q+2≤ w) (tagFit : tag<4) (fa : a<2^q) (fb : b<2^q)
    (wordEq : word.toNat=frameDigits q tag a b 0 0) (shiftEq : shift.toNat=q) :
    (popJobWord word shift).1.toNat=a ∧
      (popJobWord word shift).2.toNat=if tag=2 then frameDigits q 1 b 0 0 0 else 0 := by
  have positive : 0<2^q := Nat.pow_pos (by decide)
  obtain ⟨count,first,second,_,_⟩:=frame_digits_decode q w tag a b 0 0 word shift wordEq shiftEq
    hw (by omega) tagFit fa fb positive positive
  have small : 4<2^w := Nat.lt_of_lt_of_le (by decide : 4<2^3) (Nat.pow_le_pow_right (by decide) hw)
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1<2^w from Nat.lt_trans (by decide) small)
  have two : ((1:BitVec w)+1).toNat=2 := by
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  suffices changeWord :
      (if BitVec.umod word ((1:BitVec w) <<< ((1:BitVec w)+1).toNat)=((1:BitVec w)+1) then
        (BitVec.umod ((word >>> ((1:BitVec w)+1).toNat) >>> shift.toNat)
          ((1:BitVec w) <<< shift.toNat) <<< ((1:BitVec w)+1).toNat)+1 else 0).toNat =
        (if tag=2 then frameDigits q 1 b 0 0 0 else 0) by
    exact ⟨first,changeWord⟩
  have choose : (BitVec.umod word ((1:BitVec w) <<< ((1:BitVec w)+1).toNat)=((1:BitVec w)+1)) ↔ tag=2 := by
    constructor
    · intro h
      rw [←count,h,two]
    · intro h
      exact BitVec.eq_of_toNat_eq (count.trans (h.trans two.symm))
  by_cases hasNext : tag=2
  · rw [if_pos (choose.mpr hasNext),if_pos hasNext]
    have fit := Nat.lt_of_lt_of_le (frame_digits_fit q 1 b 0 0 0 (by decide) fb positive positive positive)
      (Nat.pow_le_pow_right (by decide) width)
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,second,two,one]
    simp only [Nat.shiftLeft_eq,Nat.reducePow,
      Nat.mod_add_mod,frameDigits,Nat.mul_zero,Nat.add_zero]
    have lim : b*4+1<2^w := by
      simpa [frameDigits,Nat.mul_comm 4 b,Nat.add_comm 1] using fit
    rw [Nat.mod_eq_of_lt lim,Nat.mul_comm b 4,Nat.add_comm (4*b) 1]
  · rw [if_neg (fun h=> hasNext (choose.mp h)),if_neg hasNext]
    rfl

theorem projection_job_record_pop (w q i x : Nat) (more : List (Nat × Nat))
    (word shift : BitVec w) (hw : 3≤ w) (width : 4*q+2≤ w) (bound : boundedJobs ((i,x)::more))
    (valid : ∀ z∈((i,x)::more), z.2<2^q) (wordEq : word.toNat=packedJobRecord q i ((i,x)::more))
    (shiftEq : shift.toNat=q) : (popJobWord word shift).1.toNat=x ∧
      (popJobWord word shift).2.toNat=packedJobRecord q i more := by
  have positive : 0<2^q := Nat.pow_pos (by decide)
  have xFit : x<2^q := valid _ List.mem_cons_self
  have entry : jobsAt i ((i,x)::more)=x::jobsAt i more := by simp [jobsAt]
  have short : (jobsAt i more).length≤1 := by
    have cap:=bound i
    rw [entry,List.length_cons] at cap
    omega
  unfold packedJobRecord at wordEq ⊢
  rw [entry] at wordEq
  cases rem : jobsAt i more with
  | nil =>
    have raw : word.toNat=frameDigits q 1 x 0 0 0 := by simpa [rem,List.getD] using wordEq
    simpa [rem,frameDigits,List.getD] using lemma92ProjectionJobRecordWords_pop_digits w q 1 x 0 word shift hw width (by decide) xFit positive raw shiftEq
  | cons y tail =>
    have empty : tail=[] := by
      simp only [rem,List.length_cons] at short
      exact List.length_eq_zero_iff.mp (by omega)
    have member : ∀ xs : List (Nat × Nat), ∀ k∈jobsAt i xs, (i,k)∈xs := by
      intro xs
      induction xs with
      | nil => simp [jobsAt]
      | cons job rest ih =>
        obtain ⟨j,k⟩:=job
        by_cases same : i=j
        · subst j
          intro y hy
          rw [show jobsAt i ((i,k)::rest)=k::jobsAt i rest by simp [jobsAt]] at hy
          rcases List.mem_cons.mp hy with eq|hy
          · subst y
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih y hy)
        · simp only [jobsAt,if_neg same]
          intro y h
          exact List.mem_cons_of_mem _ (ih _ h)
    have yFit : y<2^q := valid _ (List.mem_cons_of_mem _ (member more y (by simp [rem])))
    have raw : word.toNat=frameDigits q 2 x y 0 0 := by simpa [rem,empty,List.getD] using wordEq
    simpa [rem,empty,List.getD] using lemma92ProjectionJobRecordWords_pop_digits w q 2 x y word shift hw width (by decide) xFit yFit raw shiftEq

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

private theorem lemma92ProjectionJobPopRAM_job_constants {w : Nat} (hw : 3≤ w) :
    (1:BitVec w).toNat=1 ∧ ((1:BitVec w)+1).toNat=2 ∧ 4<2^w := by
  have four : 4<2^w := Nat.lt_of_lt_of_le (by decide : 4<2^3)
    (Nat.pow_le_pow_right (by decide) hw)
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (Nat.lt_trans (by decide : 1<4) four)
  have two : ((1:BitVec w)+1).toNat=2 := by
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  exact ⟨one,two,four⟩

private theorem lemma92ProjectionJobPopRAM_job_tag {w q i : Nat} (hw : 3≤ w) (jobs : List (Nat×Nat))
    (bound : boundedJobs jobs) (x : BitVec w) (repr : x.toNat=packedJobRecord q i jobs) :
    (BitVec.umod x ((1:BitVec w) <<< ((1:BitVec w)+1).toNat)).toNat=(jobsAt i jobs).length := by
  obtain ⟨one,two,four⟩:=lemma92ProjectionJobPopRAM_job_constants hw
  rw [BitVec.umod_eq,BitVec.toNat_umod,BitVec.toNat_shiftLeft,one,two,Nat.shiftLeft_eq,Nat.one_mul,show 2^2=4 by decide,
    Nat.mod_eq_of_lt four,repr]
  exact projection_job_record_occupancy q i jobs bound

private theorem lemma92ProjectionJobPopRAM_job_tag_flag {w : Nat} (hw : 3≤ w) (tag : BitVec w) (legal : tag.toNat≤2) :
    tag >>> (1:BitVec w).toNat=if tag=(1:BitVec w)+1 then 1 else 0 := by
  obtain ⟨one,two,_⟩:=lemma92ProjectionJobPopRAM_job_constants hw
  by_cases eq : tag=(1:BitVec w)+1
  · rw [if_pos eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,eq,one,two,Nat.shiftRight_eq_div_pow,Nat.reducePow,Nat.reduceDiv]
  · rw [if_neg eq]
    have h : tag.toNat<2 := by
      have above : tag.toNat≠2 := fun same=> eq (BitVec.eq_of_toNat_eq (same.trans two.symm))
      omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,one,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem projection_job_pop_ram {w q i x : Nat} (hw : 3≤ w) (width : 4*q+2≤ w)
    (ω : Nat → BitVec w) (c : Config w) (pc : c.pc=0) (more : List (Nat×Nat))
    (bound : boundedJobs ((i,x)::more)) (valid : ∀ z∈((i,x)::more),z.2<2^q)
    (repr : (c.mem 7).toNat=packedJobRecord q i ((i,x)::more)) (field : (c.mem 12).toNat=q) :
    let d:=run popJobCode ω c 13
    d.pc=13 ∧ (d.mem 6).toNat=x ∧ (d.mem 7).toNat=packedJobRecord q i more ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  let tag := BitVec.umod (c.mem 7) ((1:BitVec w) <<< ((1:BitVec w)+1).toNat)
  have legal : tag.toNat≤2 := by
    change (BitVec.umod (c.mem 7) ((1:BitVec w) <<< ((1:BitVec w)+1).toNat)).toNat≤2
    rw [lemma92ProjectionJobPopRAM_job_tag hw ((i,x)::more) bound (c.mem 7) repr]
    exact bound i
  let body := c.mem 7 >>> ((1:BitVec w)+1).toNat
  let radix := (1:BitVec w) <<< (c.mem 12).toNat
  let replacement := (BitVec.umod (body >>> (c.mem 12).toNat) radix <<< ((1:BitVec w)+1).toNat)+1
  have masked : replacement * (tag >>> (1:BitVec w).toNat) =
      (if tag=(1:BitVec w)+1 then replacement else 0) := by
    rw [lemma92ProjectionJobPopRAM_job_tag_flag hw tag legal]
    split <;> simp
  obtain ⟨head,popped⟩:=projection_job_record_pop w q i x more (c.mem 7) (c.mem 12)
    hw width bound valid repr field
  simp only [popJobWord] at head popped
  change (if tag=(1:BitVec w)+1 then replacement else 0).toNat=packedJobRecord q i more at popped
  rw [←masked] at popped
  rw [show 13=popJobCode.length by rfl,own_instruction_fold ω popJobCode c pc (by decide)]
  simpa [popJobCode,localInstruction,atBase,step,Config.assign,Function.update,pc,
    tag,body,radix,replacement,BitVec.umod_eq] using And.intro head popped

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopCaller -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionJobPopCaller_reg_eval_unwritten {w i : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w)
    (away : i∉regCells ops) : regEval ops mem i=mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at away
    exact (ih (a.apply mem) away.2).trans (Function.update_of_ne away.1 _ _)

theorem inline_projection_job_pop {P : Program} {w q i x : Nat} (ω : Nat → BitVec w)
    (c : Config w) (more : List (Nat×Nat))
    (site : ∀ j<13,P[c.pc+j]?=popJobCode[j]?) (hw : 3≤ w) (width : 4*q+2≤ w)
    (bounded : boundedJobs ((i,x)::more)) (fit : ∀ z∈((i,x)::more),z.2<2^q)
    (record : (c.mem 7).toNat=packedJobRecord q i ((i,x)::more)) (field : (c.mem 12).toNat=q) :
    let d := run P ω c 13
    d.pc=c.pc+13 ∧ (d.mem 6).toNat=x ∧ (d.mem 7).toNat=packedJobRecord q i more ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉Finset.Icc 1 7,d.mem j=c.mem j) ∧
    ∀ t≤13,(run P ω c t).written ⊆ c.written ∪ Finset.Icc 1 7 := by
  let z := {c with pc:=0}
  have shape : popJobCode=lemma92ProjectionJobPopCaller_popJobOps.map Assignment.instr := rfl
  have cells : regCells lemma92ProjectionJobPopCaller_popJobOps = Finset.Icc 1 7 := by decide
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit P ω lemma92ProjectionJobPopCaller_popJobOps c (by
    intro j hj
    simpa only [shape,List.getElem?_map] using site j hj)
  have own := reg_circuit popJobCode ω lemma92ProjectionJobPopCaller_popJobOps z (by
    intro j _
    simp only [z,zero_add,shape,List.getElem?_map])
  obtain ⟨_,head,tail,_,_,_⟩ := projection_job_pop_ram hw width ω z rfl more bounded fit record field
  let d := run P ω c 13
  change d.mem=regEval lemma92ProjectionJobPopCaller_popJobOps c.mem at mem
  have same : d.mem=(run popJobCode ω z 13).mem := mem.trans own.2.1.symm
  refine ⟨pc,(congrArg (fun m : ℕ→BitVec w=> (m 6).toNat) same).trans head,
    (congrArg (fun m : ℕ→BitVec w=> (m 7).toNat) same).trans tail,inp,out,coin,?_,?_⟩
  · intro j hj
    change d.mem j=c.mem j
    rw [mem]
    exact lemma92ProjectionJobPopCaller_reg_eval_unwritten _ _ (by rwa [cells])
  · intro t ht
    apply (run_written_mono P ω c ht).trans
    change (run P ω c lemma92ProjectionJobPopCaller_popJobOps.length).written ⊆ _
    rw [wr,cells]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

set_option maxHeartbeats 500000 in

theorem write_popped_job {P : Program} {w q i x base off entry : ℕ}
    (code : JobPopWriteAt P entry) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (more : List (ℕ×ℕ)) (bounded : boundedJobs ((i,x)::more)) (fit : ∀ z∈((i,x)::more),z.2<2^q)
    (record : (c.mem 7).toNat=packedJobRecord q i ((i,x)::more)) (shift : (c.mem 12).toNat=q)
    (pos : (c.mem 20).toNat=off) (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base)
    (field : (c.mem 23).toNat=4*q+2) (hw : 3≤ w) (width : 4*q+2≤ w)
    (safe : 24≤ base) (cap : base+off/w+1<2^w) :
    let d:=run P ω c 45
    d.pc=entry+45 ∧ (d.mem 16).toNat=x ∧
    (∀ j,readBit d.mem base j = if off≤ j ∧ j< off+(4*q+2) then
      (packedJobRecord q i more).testBit (j-off) else readBit c.mem base j) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ a∉insert 16 (putFieldCells base off w),d.mem a=c.mem a) ∧
    ∀ t≤45,(run P ω c t).written ⊆ c.written ∪ insert 16 (putFieldCells base off w) := by
  let a:=run P ω c 13
  obtain ⟨atA,head,tail,inpA,outA,coinA,keepA,usedA⟩ := inline_projection_job_pop ω c more
    (by rw [pc]; exact code.pop) hw width bounded fit record shift
  have aPc : a.pc=entry+13 := atA.trans (congrArg (·+13) pc)
  let b:=run P ω a 6
  obtain ⟨atB,mem,inpB,outB,coinB,usedB⟩ := reg_circuit P ω jobPopStoreOps a (by rw [aPc]; exact code.args)
  change b.mem=regEval jobPopStoreOps a.mem at mem
  have bPc : b.pc=entry+19 := atB.trans (congrArg (·+6) aPc)
  have args : (b.mem 16).toNat=x ∧ (b.mem 15).toNat=packedJobRecord q i more ∧
      (b.mem 1).toNat=off ∧ (b.mem 2).toNat=w ∧ (b.mem 3).toNat=base ∧ (b.mem 4).toNat=4*q+2 := by
    rw [mem]
    change (a.mem 6).toNat=x at head
    change (a.mem 7).toNat=packedJobRecord q i more at tail
    simp [jobPopStoreOps,regEval,Assignment.apply,RegOp.eval,head,tail,
      show (a.mem 20).toNat=off from (congrArg BitVec.toNat (keepA 20 (by decide))).trans pos,
      show (a.mem 21).toNat=w from (congrArg BitVec.toNat (keepA 21 (by decide))).trans word,
      show (a.mem 22).toNat=base from (congrArg BitVec.toNat (keepA 22 (by decide))).trans area,
      show (a.mem 23).toNat=4*q+2 from (congrArg BitVec.toNat (keepA 23 (by decide))).trans field]
  obtain ⟨val16,val15,offset,wordB,baseB,fieldB⟩:=args
  have keepB (j : ℕ) (lo : 16< j) : b.mem j=a.mem j := by
    rw [mem]
    simp [jobPopStoreOps,regEval,Assignment.apply,Function.update_of_ne,
      show j≠16 by omega,show j≠15 by omega,show j≠1 by omega,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega]
  obtain ⟨finish,ins,outs,coins,bits,frame,used⟩:=inline_packed_field_store code.store ω b bPc
    (by omega) width offset wordB baseB fieldB (by omega) cap
  have big : 16< base+off/w := (show 16< base by omega).trans_le (Nat.le_add_right _ _)
  have v16 := frame 16 (by simp [putFieldCells]; omega)
  let arena := insert 16 (putFieldCells base off w)
  have low : Finset.range 16 ⊆ arena := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have chargeA : a.written ⊆ c.written ∪ arena := (usedA 13 le_rfl).trans
    (Finset.union_subset_union_right ((by decide : Finset.Icc 1 7 ⊆ Finset.range 16).trans low))
  have regs : regCells jobPopStoreOps ⊆ arena := by
    apply (show regCells jobPopStoreOps ⊆ insert 16 (Finset.range 16) by decide).trans
    exact Finset.insert_subset_insert _ Finset.subset_union_left
  have chargeB : b.written ⊆ c.written ∪ arena := by
    change (run P ω a jobPopStoreOps.length).written ⊆ _
    rw [usedB]
    exact Finset.union_subset chargeA (regs.trans Finset.subset_union_right)
  have charge := (used 26 le_rfl).trans (Finset.union_subset chargeB ((Finset.subset_insert ..).trans Finset.subset_union_right))
  have eqRun : run P ω c 45=run P ω b 26 := by
    change run P ω c ((13+6)+26)=_
    rw [run_add,run_add]
  dsimp only
  rw [eqRun]
  refine ⟨finish,(congrArg BitVec.toNat v16).trans val16,?_,ins.trans (inpB.trans inpA),
    outs.trans (outB.trans outA),coins.trans (coinB.trans coinA),?_,?_⟩
  · intro j
    rw [bits]
    split
    · change (b.mem 15).toNat.testBit _=_
      rw [val15]
    · unfold readBit
      have ge := safe.trans (Nat.le_add_right base (j/w))
      rw [keepB _ (by omega),keepA _ (by simp; omega)]
  · intro j hj
    simp only [Finset.mem_insert,not_or] at hj
    have above : 16< j := by
      have bound : 16≤ j := Nat.le_of_not_gt (fun h=> hj.2 (Finset.mem_union_left _ (Finset.mem_range.mpr h)))
      exact lt_of_le_of_ne bound (Ne.symm hj.1)
    exact (frame j hj.2).trans ((keepB j above).trans (keepA j (by simp; omega)))
  · intro t ht
    exact (run_written_mono P ω c ht).trans (by rw [eqRun]; exact charge)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankPop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem read_pop_job_bank {P : Program} {w q i x base off entry : ℕ}
    (code : JobBankPopAt P entry) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (more : List (ℕ×ℕ)) (bounded : boundedJobs ((i,x)::more)) (fit : ∀ z∈((i,x)::more),z.2<2^q)
    (image : ∀ j<4*q+2,readBit c.mem base (off+j)=(packedJobRecord q i ((i,x)::more)).testBit j)
    (shift : (c.mem 12).toNat=q) (pos : (c.mem 20).toNat=off) (word : (c.mem 21).toNat=w)
    (area : (c.mem 22).toNat=base) (field : (c.mem 23).toNat=4*q+2)
    (hw : 3≤ w) (width : 4*q+2≤ w) (safe : 24≤ base) (cap : base+off/w+1<2^w) :
    let d:=run P ω c 65
    d.pc=entry+65 ∧ (d.mem 16).toNat=x ∧
    (∀ j,readBit d.mem base j = if off≤ j ∧ j< off+(4*q+2) then
      (packedJobRecord q i more).testBit (j-off) else readBit c.mem base j) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉insert 16 (putFieldCells base off w),d.mem j=c.mem j) ∧
    ∀ t≤65,(run P ω c t).written ⊆ c.written ∪ insert 16 (putFieldCells base off w) := by
  let a:=run P ω c 4
  obtain ⟨loc,mem,inA,outA,coinA,wrA⟩:=reg_circuit P ω jobBankAddressOps c (by rw [pc]; exact code.address)
  have aPc : a.pc=entry+4 := loc.trans (congrArg (·+4) pc)
  change a.mem=regEval jobBankAddressOps c.mem at mem
  have abi : (a.mem 1).toNat=off ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=4*q+2 := by
    rw [mem]; simp [jobBankAddressOps,regEval,Assignment.apply,RegOp.eval,pos,word,area,field]
  have keepA (j : ℕ) (lo : 4< j) : a.mem j=c.mem j := by
    rw [mem]
    simp [jobBankAddressOps,regEval,Assignment.apply,Function.update_of_ne,show j≠1 by omega,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega]
  let b:=run P ω a 16
  obtain ⟨bPc,inB,outB,coinB,read,keepB,wrB⟩:=inline_packed_field_read code.load ω a aPc
    (by omega) width abi.1 abi.2.1 abi.2.2.1 abi.2.2.2 (by omega) cap
  have keep (j : ℕ) (hi : 10< j) : b.mem j=c.mem j := by
    apply (keepB j ?_).trans (keepA j (by omega))
    simp only [getFieldCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have bitsA (j : ℕ) : readBit a.mem base j=readBit c.mem base j := by
    unfold readBit
    rw [keepA _ ((show 4< base by omega).trans_le (Nat.le_add_right _ _))]
  let recWord:=packedJobRecord q i ((i,x)::more)
  have atWord : SlotsAt a.mem base off (4*q+2) [recWord] :=
    ⟨fun j hj=>(bitsA _).trans (image j hj),trivial⟩
  have good := job_record_fits q i ((i,x)::more) bounded (fun z hz=> fit z hz)
  have record := slot_read_exact [] atWord good _ read
  have bv : (b.mem 7).toNat=recWord := by
    change b.mem 7 = BitVec.ofNat w recWord at record
    rw [record,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (good.trans_le (Nat.pow_le_pow_right (by decide) width))]
  have valmem (j : ℕ) (hi : 10< j) := congrArg BitVec.toNat (keep j hi)
  obtain ⟨done,answer,bits,ins,outs,coins,frame,used⟩:= write_popped_job code.update ω b bPc more bounded fit bv
    ((valmem 12 (by decide)).trans shift) ((valmem 20 (by decide)).trans pos)
    ((valmem 21 (by decide)).trans word) ((valmem 22 (by decide)).trans area)
    ((valmem 23 (by decide)).trans field) hw width safe cap
  let arena:=insert 16 (putFieldCells base off w)
  have regs : Finset.range 16⊆arena := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have usedA : a.written⊆c.written∪arena := by
    change (run P ω c jobBankAddressOps.length).written⊆_
    rw [wrA]
    exact Finset.union_subset_union_right ((by decide : regCells jobBankAddressOps⊆Finset.range 16).trans regs)
  have usedB : b.written⊆c.written∪arena := (wrB 16 le_rfl).trans (Finset.union_subset usedA
    (((by decide : getFieldCells⊆Finset.range 16).trans regs).trans Finset.subset_union_right))
  have charge := (used 45 le_rfl).trans (Finset.union_subset usedB Finset.subset_union_right)
  have eqRun : run P ω c 65=run P ω b 45 := by
    change run P ω c ((4+16)+45)=_
    rw [run_add,run_add]
  dsimp only
  rw [eqRun]
  refine ⟨done,answer,?_,ins.trans (inB.trans inA),outs.trans (outB.trans outA),coins.trans (coinB.trans coinA),?_,?_⟩
  · intro j
    rw [bits]
    split
    · rfl
    · unfold readBit
      rw [keep _ ((show 10< base by omega).trans_le (Nat.le_add_right _ _))]
  · intro j hj
    apply (frame j hj).trans (keep j ?_)
    by_contra! low
    exact hj (regs (Finset.mem_range.mpr (by omega)))
  · intro t ht
    exact (run_written_mono P ω c ht).trans (by rw [eqRun]; exact charge)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankStep -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem pop_pending_projection_job_with_bits {P : Program} {w q d i x base origin entry : ℕ}
    (code : JobBankPopAt P entry) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (more : List (ℕ×ℕ)) (ord : orderedJobs d ((i,x)::more))
    (bound : boundedJobs ((i,x)::more)) (fit : ∀ z∈((i,x)::more),z.2<2^q)
    (old : HeaderImage c base origin (packedJobBankImage d q ((i,x)::more)))
    (shift : (c.mem 12).toNat=q) (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base)
    (field : (c.mem 23).toNat=4*q+2) (hw : 3≤ w) (width : 4*q+2≤ w) (safe : 24≤ base) :
    let off:=origin+i*(4*q+2)
    (c.mem 20).toNat=off → base+off/w+1<2^w →
    let z:=run P ω c 65
    findJobDepth (fun k=> packedJobRecord q k ((i,x)::more)%4) d=some i ∧
    z.pc=entry+65 ∧ (z.mem 16).toNat=x ∧ HeaderImage z base origin (packedJobBankImage d q more) ∧
    (∀ j,readBit z.mem base j = if off≤ j ∧ j< off+(4*q+2) then
      (packedJobRecord q i more).testBit (j-off) else readBit c.mem base j) ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j∉insert 16 (putFieldCells base off w), z.mem j=c.mem j) ∧
    ∀ t≤65,(run P ω c t).written ⊆ c.written ∪ insert 16 (putFieldCells base off w) := by
  intro off pos cap z
  have live : i≤ d := ord.1
  have read := (job_bank_image_iff c _).mp old i live
  obtain ⟨endAt,value,bits,ins,outs,coins,frame,used⟩ := read_pop_job_bank code ω c pc more bound fit
    read shift pos word area field hw width safe cap
  exact ⟨projection_job_scan_packed d q i x more ord bound,endAt,value,popped_bank_image more old bits,bits,
    ins,outs,coins,frame,used⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDispatchRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem dispatch_projection_job {P : Program} {w q d i x base origin entry empty : ℕ}
    (site : JobDispatchAt P entry empty) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (more : List (ℕ×ℕ)) (ord : orderedJobs d ((i,x)::more)) (bounded : boundedJobs ((i,x)::more))
    (fit : ∀ z∈((i,x)::more), z.2<2^q) (image : HeaderImage c base origin (packedJobBankImage d q ((i,x)::more)))
    (depth : (c.mem 17).toNat=d) (org : (c.mem 30).toNat=origin) (word : (c.mem 21).toNat=w)
    (area : (c.mem 22).toNat=base) (stride : (c.mem 23).toNat=4*q+2) (shift : (c.mem 12).toNat=q)
    (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 36≤ base) (countFit : 2*(d+1)<2^w)
    (endFit : origin+d*(4*q+2)<2^w) (cap : base+(origin+d*(4*q+2))/w+1<2^w) :
    let off:=origin+i*(4*q+2)
    let arena:=jobSearchCells ∪ insert 16 (putFieldCells base off w)
    ∃ t,let z:=run P ω c t
      z.pc=entry+111 ∧ (z.mem 16).toNat=x ∧ (z.mem 20).toNat=off ∧ (z.mem 34).toNat=i ∧
      HeaderImage z base origin (packedJobBankImage d q more) ∧
      (∀ j,readBit z.mem base j = if off≤ j ∧ j< off+(4*q+2) then
        (packedJobRecord q i more).testBit (j-off) else readBit c.mem base j) ∧
      z.mem 30=c.mem 30 ∧ z.mem 31=c.mem 31 ∧ z.mem 32=c.mem 32 ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ j∉arena,z.mem j=c.mem j) ∧
      ∀ u≤ t,(run P ω c u).written ⊆ c.written∪arena := by
  intro off arena
  obtain ⟨n,loc,choice,originAt,modulus,inA,outA,coinA,keepA,usedA⟩:=search_job_bank site.search ω c pc
    ((i,x)::more) bounded image depth org word area stride hw safe countFit endFit cap
  let a:=run P ω c n
  have chosen:=projection_job_scan_packed d q i x more ord bounded
  rw [chosen] at loc
  obtain ⟨address,level⟩:=choice i chosen
  have small : jobSearchCells⊆Finset.range 36 := by decide
  have im : HeaderImage a base origin (packedJobBankImage d q ((i,x)::more)) := by
    intro j h
    apply Eq.trans _ (image j h)
    unfold readBit
    rw [keepA]
    exact fun mem=> Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _)) (Finset.mem_range.mp (small mem))
  have valmem (j : ℕ) (hj : j∉jobSearchCells) : (a.mem j).toNat=(c.mem j).toNat := congrArg BitVec.toNat (keepA j hj)
  have bound : base+off/w+1<2^w := by
    have smallOff:=Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right (4*q+2) ord.1) origin) (c:=w)
    exact (Nat.succ_le_succ (Nat.add_le_add_left smallOff base)).trans_lt cap
  obtain ⟨_,done,value,bank,bits,ins,outs,coins,keep,writes⟩:=pop_pending_projection_job_with_bits site.pop ω a loc more ord
    bounded fit im ((valmem 12 (by decide)).trans shift) ((valmem 21 (by decide)).trans word)
    ((valmem 22 (by decide)).trans area) ((valmem 23 (by decide)).trans stride) hw wide (by omega) address bound
  have save (j : ℕ) (low : 16< j) (high : j< base) : (run P ω a 65).mem j=a.mem j := by
    apply keep
    change j∉insert 16 (putFieldCells base off w)
    have lo := high.trans_le (Nat.le_add_right base (off/w))
    simp only [Finset.mem_insert,putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_singleton,not_or]; omega
  have earlier : a.written⊆c.written∪arena := (usedA n le_rfl).trans (Finset.union_subset_union_right Finset.subset_union_left)
  have charge := (writes 65 le_rfl).trans (Finset.union_subset earlier (Finset.subset_union_right.trans Finset.subset_union_right))
  refine ⟨n+65,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨done,value,(congrArg BitVec.toNat (save 20 (by decide) (by omega))).trans address,
    (congrArg BitVec.toNat (save 34 (by decide) (by omega))).trans level,bank,?_,
    (save 30 (by decide) (by omega)).trans originAt,(save 31 (by decide) (by omega)).trans (keepA 31 (by decide)),
    (save 32 (by decide) (by omega)).trans modulus,ins.trans inA,outs.trans outA,coins.trans coinA,?_,?_⟩
  · intro j
    rw [bits]
    split
    · rfl
    · unfold readBit
      rw [keepA]
      exact fun mem=> Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _)) (Finset.mem_range.mp (small mem))
  · intro j away
    exact (keep j (fun h=> away (Finset.mem_union_right _ h))).trans (keepA j (fun h=> away (Finset.mem_union_left _ h)))
  · intro u hu
    exact (run_written_mono P ω c hu).trans (by rw [run_add]; exact charge)

theorem dispatch_projection_empty {P : Program} {w q d base origin entry empty : ℕ}
    (site : JobDispatchAt P entry empty) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (image : HeaderImage c base origin (packedJobBankImage d q []))
    (depth : (c.mem 17).toNat=d) (org : (c.mem 30).toNat=origin) (word : (c.mem 21).toNat=w)
    (area : (c.mem 22).toNat=base) (stride : (c.mem 23).toNat=4*q+2)
    (hw : 3≤ w) (safe : 36≤ base) (countFit : 2*(d+1)<2^w)
    (endFit : origin+d*(4*q+2)<2^w) (cap : base+(origin+d*(4*q+2))/w+1<2^w) :
    ∃ t,let z:=run P ω c t
      z.pc=empty ∧ z.mem 30=c.mem 30 ∧ z.mem 32=c.mem 32 ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ j∉jobSearchCells,z.mem j=c.mem j) ∧
      ∀ u≤ t,(run P ω c u).written⊆c.written∪jobSearchCells := by
  have counts : (fun j=> packedJobRecord q j []%4)=fun _=>0 := by
    funext j
    simp [packedJobRecord,jobsAt,frameDigits]
  have scan (k : ℕ) : findJobDepth (fun _=>0) k=none := by
    induction k with
    | zero => rfl
    | succ k ih => simp [findJobDepth,ih]
  obtain ⟨t,loc,_,originAt,modulus,ins,outs,coins,keep,used⟩ := search_job_bank site.search ω c pc
    [] (fun j=> by simp [jobsAt]) image depth org word area stride hw safe countFit endFit cap
  exact ⟨t,by simpa [counts,scan] using loc,originAt,modulus,ins,outs,coins,keep,used⟩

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

/- Stage.ProjectionJobTerminal -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem route_projection_job {P : Program} {w d i entry frame scan : ℕ}
    (site : JobTerminalAt P entry frame scan) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (depth : (c.mem 17).toNat=d) (level : (c.mem 34).toNat=i) (ord : i≤ d) (fit : 2*d<2^w) :
    let a:=c.assign 35 (c.mem 34-c.mem 17)
    run P ω c 2={a with pc:=if i< d then frame else entry+2} := by
  have sign : (c.mem 34-c.mem 17).msb=decide (i< d) := by
    rw [signed_compare _ _ (by omega) (by omega),level,depth]
  let a:=c.assign 35 (c.mem 34-c.mem 17)
  have first : run P ω c 1=a := by
    change step P ω c=_
    rw [step,pc,site.sub]
  change run P ω c (1+1)=_
  rw [run_succ,first,step,show a.pc=entry+1 from congrArg (·+1) pc,site.test]
  have flag : (a.mem 35).msb=decide (i< d) := by simpa [a,Config.assign] using sign
  change (if (a.mem 35).msb then {a with pc:=frame} else {a with pc:=entry+2})=_
  rw [flag]
  by_cases small : i< d <;> simp [small,a,Config.assign,pc]

theorem run_projection_terminal {P : Program} {w d q entry frame scan : ℕ}
    (site : JobTerminalAt P entry frame scan) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (depth : (c.mem 17).toNat=d) (level : (c.mem 34).toNat=d) (fit : 2*d<2^w)
    (stride : (c.mem 23).toNat=4*q+2) (hw : 2≤ w) :
    let z:=run P ω c 8
    z.pc=scan ∧ z.mem 36=c.mem 37 ∧ z.mem 37=c.mem 16 ∧ (z.mem 12).toNat=q ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j∉({10,12,35,36,37}:Finset ℕ),z.mem j=c.mem j) ∧
    z.written=c.written∪{10,12,35,36,37} := by
  let a:=run P ω c 2
  have rotate : a={c.assign 35 (c.mem 34-c.mem 17) with pc:=entry+2} := by
    simpa only [Nat.lt_irrefl,if_false] using route_projection_job site ω c pc depth level le_rfl fit
  let b:=run P ω a 5
  obtain ⟨bpc,mem,ins,outs,coins,used⟩:=reg_circuit P ω jobTerminalOps a
    (by rw [rotate]; exact site.rotate)
  have loc : b.pc=entry+7 := by change (run P ω a jobTerminalOps.length).pc=_; rw [bpc,rotate]; rfl
  have finish : run P ω c 8={b with pc:=scan} := by
    change run P ω c (2+(5+1))=_
    rw [run_add,run_succ,step,show (run P ω (run P ω c 2) 5).pc=entry+7 from loc,site.back]
  have twoFit : 2<2^w := Nat.lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) hw)
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt twoFit]
  have shift : (c.mem 23 >>> ((1:BitVec w)+1).toNat).toNat=q := by
    rw [BitVec.toNat_ushiftRight,two,stride,Nat.shiftRight_eq_div_pow]
    change (4*q+2)/4=q
    omega
  change b.mem=regEval jobTerminalOps a.mem at mem
  dsimp only
  rw [finish]
  refine ⟨rfl,?_,?_,?_,ins.trans (by rw [rotate]; rfl),outs.trans (by rw [rotate]; rfl),
    coins.trans (by rw [rotate]; rfl),?_,?_⟩
  · change b.mem 36=_
    rw [mem,rotate]; simp [jobTerminalOps,regEval,Assignment.apply,RegOp.eval,Config.assign]
  · change b.mem 37=_
    rw [mem,rotate]; simp [jobTerminalOps,regEval,Assignment.apply,RegOp.eval,Config.assign]
  · change (b.mem 12).toNat=_
    rw [mem,rotate]
    change (c.mem 23 >>> ((1:BitVec w)+1).toNat).toNat=q
    exact shift
  · intro j away
    change b.mem j=c.mem j
    rw [mem,rotate]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at away
    simp [jobTerminalOps,regEval,Assignment.apply,Config.assign,Function.update_of_ne,
      away.1,away.2.1,away.2.2.1,away.2.2.2.1,away.2.2.2.2]
  · change b.written=_
    change b.written=a.written∪regCells jobTerminalOps at used
    rw [used,rotate]
    change insert 35 c.written∪regCells jobTerminalOps=_
    rw [show regCells jobTerminalOps={10,12,36,37} by decide]
    ext j
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

end ExactPatternStream.HashProof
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

theorem job_kernel_bits {w base origin d q : ℕ} (hw : 0< w) :
    (jobKernelCells w base origin d q).card*w≤ d*(4*q+2)+41*w := by
  let last:=origin+d*(4*q+2)
  have cells:=Finset.card_union_le (Finset.range 38) (Finset.Icc (base+origin/w) (base+last/w+1))
  change (jobKernelCells w base origin d q).card≤ _ at cells
  rw [Finset.card_range,Nat.card_Icc] at cells
  have carry : last/w≤ origin/w+d*(4*q+2)/w+1 := by
    rw [show last=origin+d*(4*q+2) from rfl,Nat.add_div hw]
    split <;> omega
  have ordered : origin/w≤ last/w := Nat.div_le_div_right (Nat.le_add_right _ _)
  have nonneg : 0≤ d*(4*q+2)/w := Nat.zero_le _
  have count : (jobKernelCells w base origin d q).card≤ d*(4*q+2)/w+41 := by omega
  have price:=Nat.mul_le_mul_right w count
  rw [Nat.add_mul] at price
  have payload:=Nat.div_mul_le_self (d*(4*q+2)) w
  omega

theorem terminal_job_cycle {P : Program} {w d q base origin frames p entry frame empty x : ℕ}
    (site : JobKernelHeadAt P entry frame empty) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (regs : JobLoopRegs c d q base origin frames p) (more : List (ℕ×ℕ))
    (ord : orderedJobs d ((d,x)::more)) (bounded : boundedJobs ((d,x)::more))
    (fit : ∀ z∈((d,x)::more),z.2<2^q) (image : HeaderImage c base origin (packedJobBankImage d q ((d,x)::more)))
    (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base) (countFit : 2*(d+1)<2^w)
    (endFit : origin+d*(4*q+2)<2^w) (cap : base+(origin+d*(4*q+2))/w+1<2^w) :
    let off:=origin+d*(4*q+2)
    ∃ t,let z:=run P ω c t
      z.pc=entry ∧ JobLoopRegs z d q base origin frames p ∧
      z.mem 36=c.mem 37 ∧ (z.mem 37).toNat=x ∧ HeaderImage z base origin (packedJobBankImage d q more) ∧
      (∀ j,readBit z.mem base j=if off≤ j ∧ j< off+(4*q+2) then
        (packedJobRecord q d more).testBit (j-off) else readBit c.mem base j) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ∀ s≤ t,(run P ω c s).written⊆c.written∪jobKernelCells w base origin d q := by
  intro off
  obtain ⟨n,loc,val,_,depth,imageA,bitsA,orgA,framesA,pA,inA,outA,coinsA,keepA,writesA⟩ :=
    dispatch_projection_job site.dispatch ω c pc more ord bounded fit image regs.depth regs.originAt regs.word
      regs.area regs.stride regs.shift hw wide (by omega) countFit endFit cap
  let a:=run P ω c n
  have savedReg (j : ℕ) (notSearch : j∉jobSearchCells) (lo : 16< j) (hi : j< base) : a.mem j=c.mem j := by
    apply keepA
    have lt:=hi.trans_le (Nat.le_add_right base (off/w))
    change j∉jobSearchCells∪insert 16 (putFieldCells base off w)
    simp only [Finset.mem_union,Finset.mem_insert,putFieldCells,Finset.mem_range,Finset.mem_singleton,not_or]
    exact ⟨notSearch,by omega,by omega,by omega,by omega⟩
  have at17 : (a.mem 17).toNat=d := (congrArg BitVec.toNat (savedReg 17 (by decide) (by decide) (by omega))).trans regs.depth
  have at23 : (a.mem 23).toNat=4*q+2 := (congrArg BitVec.toNat (savedReg 23 (by decide) (by decide) (by omega))).trans regs.stride
  obtain ⟨done,first,last,shift,inB,outB,coinsB,keepB,writesB⟩:=run_projection_terminal site.terminal ω a loc
    at17 depth (by omega) at23 (by omega)
  let b:=run P ω a 8
  have heap (j : ℕ) : readBit b.mem base j=readBit a.mem base j := by
    unfold readBit
    rw [keepB]
    have high := safe.trans (Nat.le_add_right base (j/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have keep (j : ℕ) (hj : j∉({10,12,35,36,37}:Finset ℕ)) := congrArg BitVec.toNat (keepB j hj)
  have keepCommon (j : ℕ) (out1 : j∉({10,12,35,36,37}:Finset ℕ)) (out2 : j∉jobSearchCells)
      (lo : 16< j) (hi : j< base) : (b.mem j).toNat=(c.mem j).toNat :=
    (keep j out1).trans (congrArg BitVec.toNat (savedReg j out2 lo hi))
  have next : JobLoopRegs b d q base origin frames p :=
    ⟨shift,(keep 17 (by decide)).trans at17,(keepCommon 21 (by decide) (by decide) (by decide) (by omega)).trans regs.word,
     (keepCommon 22 (by decide) (by decide) (by decide) (by omega)).trans regs.area,(keep 23 (by decide)).trans at23,
     (keep 30 (by decide)).trans ((congrArg BitVec.toNat orgA).trans regs.originAt),
     (keep 31 (by decide)).trans ((congrArg BitVec.toNat framesA).trans regs.framesAt),
     (keep 32 (by decide)).trans ((congrArg BitVec.toNat pA).trans regs.modulus)⟩
  have usedA := (writesA n le_rfl).trans (Finset.union_subset_union_right (job_dispatch_cells (i:=d) le_rfl))
  have usedB : b.written⊆c.written∪jobKernelCells w base origin d q := by
    change (run P ω a 8).written⊆_
    rw [writesB]
    exact Finset.union_subset usedA (((by decide : ({10,12,35,36,37}:Finset ℕ)⊆Finset.range 38).trans
      Finset.subset_union_left).trans Finset.subset_union_right)
  refine ⟨n+8,?_⟩
  dsimp only
  rw [run_add]
  exact ⟨done,next,first.trans (savedReg 37 (by decide) (by decide) (by omega)),(congrArg BitVec.toNat last).trans val,
    fun j hj=>(heap _).trans (imageA j hj),fun j=>(heap _).trans (bitsA j),inB.trans inA,outB.trans outA,coinsB.trans coinsA,
    fun s hs=>(run_written_mono P ω c hs).trans (by rw [run_add]; exact usedB)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionInteriorReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem FrameReturnRegs.transport {w d q base jobs frames p i : ℕ} {c e : Config w}
    (h : FrameReturnRegs c d q base jobs frames p i)
    (keep : ∀ r,25 ≤ r → r ≤ 34 → e.mem r=c.mem r) : FrameReturnRegs e d q base jobs frames p i :=
  ⟨(congrArg BitVec.toNat (keep 25 (by decide) (by decide))).trans h.word,
   (congrArg BitVec.toNat (keep 26 (by decide) (by decide))).trans h.area,
   (congrArg BitVec.toNat (keep 27 (by decide) (by decide))).trans h.stride,
   (congrArg BitVec.toNat (keep 30 (by decide) (by decide))).trans h.jobsAt,
   (congrArg BitVec.toNat (keep 31 (by decide) (by decide))).trans h.framesAt,
   (congrArg BitVec.toNat (keep 32 (by decide) (by decide))).trans h.modulus,
   (congrArg BitVec.toNat (keep 33 (by decide) (by decide))).trans h.depth,
   (congrArg BitVec.toNat (keep 34 (by decide) (by decide))).trans h.level⟩

theorem select_frame_children {P : Program} {w entry scan : ℕ}
    (site : JobFrameTailAt P entry scan) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 3 ≤ w) (bounded : (c.mem 17).toNat ≤ 2) :
    let send := (c.mem 17).toNat=0
    let clocks := if send then 3 else 4
    let z := run P ω c clocks
    z.pc=(if send then entry+4 else entry+43) ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ r, r ≠ 35 → z.mem r=c.mem r) ∧ z.written=c.written∪{35} := by
  let a:=run P ω c 2
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω frameTagOps c (by rw [pc]; exact site.tag)
  change a.mem=regEval frameTagOps c.mem at mem
  have atA : a.pc=entry+2 := loc.trans (congrArg (·+2) pc)
  have capacity : 8 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have sign : (a.mem 35).msb=decide ((c.mem 17).toNat=0) := by
    rw [mem]
    simpa [frameTagOps,regEval,Assignment.apply,RegOp.eval] using header_zero_test (show 0 < w by omega)
      (c.mem 17) (by omega)
  have pass (r : ℕ) (away : r ≠ 35) : a.mem r=c.mem r := by
    rw [mem]
    simp [frameTagOps,regEval,Assignment.apply,Function.update_of_ne,away]
  have charged : a.written=c.written∪{35} :=
    writes.trans (congrArg (c.written∪·) (show regCells frameTagOps={35} by decide))
  dsimp only
  by_cases zero : (c.mem 17).toNat=0
  · simp only [if_pos zero]
    have move : run P ω c 3={a with pc:=entry+4} := by
      rw [show 3=2+1 from rfl,run_succ]
      change step P ω a=_
      rw [step,atA,site.branch]; simp only [sign,decide_eq_true zero,if_true]
    rw [move]
    exact ⟨rfl,ins,outs,coins,pass,charged⟩
  · simp only [if_neg zero]
    have first : run P ω c 3={a with pc:=entry+3} := by
      rw [show 3=2+1 from rfl,run_succ]
      change step P ω a=_
      rw [step,atA,site.branch]; simp only [sign,decide_eq_false zero,Bool.false_eq_true,if_false]
    have move : run P ω c 4={a with pc:=entry+43} := by
      rw [show 4=3+1 from rfl,run_succ,first,step,site.bypass]
    rw [move]
    exact ⟨rfl,ins,outs,coins,pass,charged⟩

theorem resume_frame_scan {P : Program} {w entry scan d q base jobs frames p i : ℕ}
    (site : JobFrameTailAt P entry scan) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry+43)
    (reg : FrameReturnRegs c d q base jobs frames p i) (hw : 3 ≤ w) (safe : 38 ≤ base) :
    let z:=run P ω c 8
    z.pc=scan ∧ JobLoopRegs z d q base jobs frames p ∧
    (∀ j,readBit z.mem base j=readBit c.mem base j) ∧ z.mem 36=c.mem 36 ∧ z.mem 37=c.mem 37 ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ z.written ⊆ c.written∪Finset.range 38 := by
  let a:=run P ω c 7
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω frameResumeOps c (by rw [pc]; exact site.resume)
  have jump : a.pc=entry+43+7 := loc.trans (congrArg (·+7) pc)
  have move : run P ω c 8={a with pc:=scan} := by
    rw [show 8=7+1 from rfl,run_succ]
    change step P ω a=_
    rw [step,jump,site.jump]
  change a.mem=regEval frameResumeOps c.mem at mem
  have two : ((1:BitVec w)+1).toNat=2 := by
    have room : 8 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1 < 2^w by omega)
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  have qAt : (c.mem 27 >>> ((1:BitVec w)+1).toNat).toNat=q := by
    rw [BitVec.toNat_ushiftRight,two,reg.stride,Nat.shiftRight_eq_div_pow]
    change (4*q+2)/4=q
    omega
  have restored : JobLoopRegs a d q base jobs frames p := by
    constructor <;> rw [mem] <;>
      simp only [frameResumeOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
        Function.update,ite_true,ite_false,dite_true,dite_false,Nat.reduceEqDiff,BitVec.or_self] <;>
      first | exact qAt | exact reg.depth | exact reg.word | exact reg.area | exact reg.stride |
        exact reg.jobsAt | exact reg.framesAt | exact reg.modulus
  have small : regCells frameResumeOps ⊆ Finset.range 36 := by decide
  have keep (j : ℕ) (high : 36 ≤ j) : a.mem j=c.mem j := by
    rw [mem]; apply regEval_preserves
    exact fun h=>(Nat.not_lt_of_ge high) (Finset.mem_range.mp (small h))
  dsimp only
  rw [move]
  exact ⟨rfl,⟨restored.shift,restored.depth,restored.word,restored.area,restored.stride,restored.originAt,restored.framesAt,restored.modulus⟩,
    fun j=> by unfold readBit; rw [keep _ ((by omega : 36 ≤ base).trans (Nat.le_add_right _ _))],
    keep 36 (by decide),keep 37 (by decide),ins,outs,coins,
    writes.le.trans (Finset.union_subset_union_right (small.trans (Finset.range_mono (by decide))))⟩

end ExactPatternStream.HashProof
end

/- Stage.HashReaderWords -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream DynBrooks MachineProof ImplementationProof

theorem parser_word_step {Q : Type} (w : ℕ) (emit : Q→ℕ→Q) (xs : BitBuffer w) (q : Q) (a : Bool) :
    let st := blockStep w (fun s ys => emit s (bitsVal ys)) (xs,q) a
    (bufferWords st.1,st.2)=parserWordStep w emit (bufferWords xs,q) a := by
  by_cases h : xs.val.length+1< w <;> simp [blockStep,bufferWords,parserWordStep,h,emptyBuf,bitsVal,bitStep]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderStageRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem stage_store_first {w : ℕ} (hw : 2≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (tag : c.mem 9=0) :
    let d:=run projectionStageCode ω c 7
    d.pc=21 ∧ d.mem 9=1 ∧ d.mem 1=c.mem 3 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have h0 : 0< w := by omega
  simp [projectionStageCode,run,Function.iterate_succ_apply',step,Config.assign,Function.update,
    pc,tag,BitVec.ofNat_add_ofNat,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes h0]

theorem stage_store_second {w : ℕ} (hw : 2≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (tag : c.mem 9=1) :
    let d:=run projectionStageCode ω c 9
    d.pc=21 ∧ d.mem 9=2 ∧ d.mem 1=c.mem 1 ∧ d.mem 2=c.mem 3 ∧ d.input=c.input ∧
      d.output=c.output ∧ d.coinPos=c.coinPos := by
  have h0 : 0< w := by omega
  simp [projectionStageCode,run,Function.iterate_succ_apply',step,Config.assign,Function.update,
    pc,tag,BitVec.ofNat_add_ofNat,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes h0]

theorem stage_compute {w : ℕ} (hw : 2≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (tag : c.mem 9=2) :
    let d:=run projectionStageCode ω c 13
    d.pc=21 ∧ d.mem 9=0 ∧ d.mem 7=(c.mem 3*c.mem 4+c.mem 1)%c.mem 6 ∧
      d.mem 8=(c.mem 3*c.mem 5+c.mem 2)%c.mem 6 ∧ d.input=c.input ∧
      d.output=c.output ∧ d.coinPos=c.coinPos := by
  have h0 : 0< w := by omega
  have h2 : BitVec.ofNat w 2-BitVec.ofNat w 1=BitVec.ofNat w 1 :=
    BitVec.ofNat_sub_ofNat_of_le 2 1 (Nat.one_lt_two_pow_iff.mpr h0.ne') (by decide)
  simp [projectionStageCode,run,Function.iterate_succ_apply',step,Config.assign,Function.update,
    pc,tag,h2,show w≠1 by omega]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderNumeric -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem coordinate_val {p : ℕ} [NeZero p] (x α a : ZMod p) :
    coordinate p x.val α.val a.val=(a+α*x).val := by
  rw [show a+α*x=x*α+a by ring,ZMod.val_add,ZMod.val_mul,Nat.mod_add_mod]
  rfl

theorem push_words_correct {p : ℕ} [Fact p.Prime] (s : List (ZMod p×ZMod p))
    (st : RoundState (ZMod p) (ZMod p×ZMod p) s.length) (x : ZMod p) :
    pushWords p s.length (encodeWords s st) x.val=encodeWords s (roundStep lemma92HashReaderNumeric_put s st x) := by
  induction s generalizing x with
  | nil => rfl
  | cons seed rest ih =>
    rcases st with ⟨f,tail⟩
    rcases f with _ | ⟨a,_|b⟩
    · rfl
    · rfl
    · simp only [encodeWords,lemma92HashReaderNumeric_frame,List.length_cons,pushWords,stageStep,roundStep,
        Nat.reduceEqDiff,if_false,coordinate_val,ih,Prod.mk.eta]

theorem flush_words_correct {p : ℕ} [Fact p.Prime] (s : List (ZMod p×ZMod p))
    (st : RoundState (ZMod p) (ZMod p×ZMod p) s.length) :
    flushWords p s.length (encodeWords s st)=
      ((roundOut lemma92HashReaderNumeric_put s st).1.val,(roundOut lemma92HashReaderNumeric_put s st).2.val) := by
  induction s with
  | nil => rfl
  | cons seed rest ih =>
    rcases st with ⟨f,tail⟩
    rcases f with _ | ⟨a,_|b⟩
    all_goals simp only [encodeWords,lemma92HashReaderNumeric_frame,List.length_cons,flushWords,Nat.reduceEqDiff,
      if_true,if_false,Prod.mk.eta,push_words_correct,ih,roundOut,finishStage,contents,List.foldl]

theorem init_words_correct {p : ℕ} [NeZero p] (s : List (ZMod p×ZMod p)) :
    initWords (s.map (fun z => (z.1.val,z.2.val))) =
      encodeWords s (roundInit (0,0) s.length) := by
  induction s with
  | nil => simp [initWords,encodeWords,roundInit]
  | cons seed rest ih =>
    simp only [List.map_cons,initWords,encodeWords,roundInit,List.length_cons,lemma92HashReaderNumeric_frame]
    rw [←ih]
    rfl

theorem projection_words_correct {p : ℕ} [Fact p.Prime] (s : List (ZMod p×ZMod p)) (xs : List (ZMod p)) :
    let out := (applyRounds s xs).foldl lemma92HashReaderNumeric_put (0,0)
    projectionWords p (s.map (fun z => (z.1.val,z.2.val))) (xs.map ZMod.val) = (out.1.val,out.2.val) := by
  have consume (ys : List (ZMod p)) (st : RoundState (ZMod p) (ZMod p×ZMod p) s.length) :
      (ys.map ZMod.val).foldl (pushWords p s.length) (encodeWords s st)=
        encodeWords s (ys.foldl (roundStep lemma92HashReaderNumeric_put s) st) := by
    induction ys generalizing st with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,List.foldl_cons,push_words_correct,ih]
  simp only [projectionWords,List.length_map,init_words_correct,consume,flush_words_correct,projection_stream]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderPhysical -/
section
namespace ExactPatternStream.HashProof
open DynBrooks

private theorem lemma92HashReaderPhysical_residue_word {p w : ℕ} (x k a modulus : BitVec w)
    (hm : modulus.toNat=p) (hx : x.toNat < p) (hk : k.toNat < p) (ha : a.toNat < p)
    (cap : p*p≤2^w) :
    ((x*k+a)%modulus).toNat=coordinate p x.toNat k.toNat a.toNat := by
  have bound := Nat.mul_le_mul (show x.toNat+1 ≤ p by omega) (le_refl p)
  have mult := Nat.mul_le_mul_left x.toNat hk.le
  have sum : x.toNat*k.toNat+a.toNat<2^w := by nlinarith
  simp only [coordinate,BitVec.toNat_umod,BitVec.toNat_add,BitVec.toNat_mul,hm,
    Nat.mod_eq_of_lt (show x.toNat*k.toNat<2^w by omega),Nat.mod_eq_of_lt sum]

theorem stage_refines_frame {w p : ℕ} (hw : 2 ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (f : ProjectionFrame) (x : ℕ) (hcount : f.count≤2)
    (pending : PendingAt c f) (inp : (c.mem 3).toNat=x) (alpha : (c.mem 4).toNat=f.alpha)
    (beta : (c.mem 5).toNat=f.beta) (modulus : (c.mem 6).toNat=p)
    (hx : x < p) (hα : f.alpha < p) (hβ : f.beta < p) (ha : f.first < p) (hb : f.second < p)
    (cap : p*p≤2^w) :
    ∃ t, t≤13 ∧
      let d:=run projectionStageCode ω c t
      d.pc=21 ∧ PendingAt d (frameAction p f x).1 ∧ emittedAt d (frameAction p f x).2 ∧
        d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have h4 : 4≤2^w := Nat.pow_le_pow_right (n:=2) (by decide) hw
  have tag {i : ℕ} (he : f.count=i) : c.mem 9=BitVec.ofNat w i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,pending.1,he,Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : f.count=0
  · obtain ⟨ctr,cnt,fst,hin,hout,hcoin⟩ := stage_store_first hw ω c pc (tag h0)
    refine ⟨7,by decide,ctr,?_,?_,hin,hout,hcoin⟩
    · simp [PendingAt,frameAction,h0,cnt,fst,inp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 1<2^w by omega)]
    · simp [frameAction,h0,emittedAt]
  by_cases h1 : f.count=1
  · obtain ⟨ctr,cnt,fst,snd,hin,hout,hcoin⟩ := stage_store_second hw ω c pc (tag h1)
    refine ⟨9,by decide,ctr,?_,?_,hin,hout,hcoin⟩
    · simp [PendingAt,frameAction,h0,h1,cnt,fst,snd,inp,pending.2.1 (by omega),BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 2<2^w by omega)]
    · simp [frameAction,h0,h1,emittedAt]
  have h2 : f.count=2 := by omega
  obtain ⟨ctr,cnt,l,r,hin,hout,hcoin⟩:=stage_compute hw ω c pc (tag h2)
  refine ⟨13,by decide,ctr,?_,?_,hin,hout,hcoin⟩
  · simp [PendingAt,frameAction,h0,h1,cnt]
  · obtain ⟨_,a,b⟩:=pending
    have first := a (by omega)
    have second := b h2
    have e1 := lemma92HashReaderPhysical_residue_word (c.mem 3) (c.mem 4) (c.mem 1) (c.mem 6) modulus
      (inp.trans_lt hx) (alpha.trans_lt hα) (first.trans_lt ha) cap
    have e2 := lemma92HashReaderPhysical_residue_word (c.mem 3) (c.mem 5) (c.mem 2) (c.mem 6) modulus
      (inp.trans_lt hx) (beta.trans_lt hβ) (second.trans_lt hb) cap
    simp only [frameAction,if_neg h0,if_neg h1,emittedAt,l,r,e1,e2,inp,alpha,beta,first,second,and_self]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameDecode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem packed_frame_value_fits {p q : ℕ} (f : ProjectionFrame)
    (fit : f.Fits p) (cap : p ≤ 2^q) : packedFrameValue q f < 2^(4*q+2) := by
  exact frame_digits_fit q f.count f.first f.second f.alpha f.beta
    (by have := fit.count_le; omega) (fit.first_lt.trans_le cap)
    (fit.second_lt.trans_le cap) (fit.alpha_lt.trans_le cap) (fit.beta_lt.trans_le cap)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem projection_frame_decode {w p q : ℕ} (hw : 3 ≤ w) (width : q < w)
    (cap : p ≤ 2^q) (f : ProjectionFrame) (fit : f.Fits p)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (word : (c.mem 7).toNat=packedFrameValue q f) (field : (c.mem 12).toNat=q) :
    let d:=run decodeFrameCode ω c 16
    (d.mem 9).toNat=f.count ∧ (d.mem 1).toNat=f.first ∧ (d.mem 2).toNat=f.second ∧
      (d.mem 4).toNat=f.alpha ∧ (d.mem 5).toNat=f.beta ∧ d.mem 3=c.mem 22 ∧ d.mem 6=c.mem 23 := by
  have count : f.count < 4 := by have := fit.count_le; omega
  have decoded := frame_digits_decode q w f.count f.first f.second f.alpha f.beta
    (c.mem 7) (c.mem 12) word field hw width count (fit.first_lt.trans_le cap)
    (fit.second_lt.trans_le cap) (fit.alpha_lt.trans_le cap) (fit.beta_lt.trans_le cap)
  rw [show 16=decodeFrameCode.length by rfl,own_instruction_fold ω decodeFrameCode c pc (by decide)]
  obtain ⟨tag,first,second,alpha,beta⟩:=decoded
  have copied : c.mem 22=c.mem 22 ∧ c.mem 23=c.mem 23 := ⟨rfl,rfl⟩
  simpa [decodeFrameCode,localInstruction,atBase,step,Config.assign,Function.update] using
    And.intro tag (And.intro first (And.intro second (And.intro alpha (And.intro beta copied))))

end ExactPatternStream.HashProof
end

/- Stage.PackedProjectionDigitsEncode -/
section
namespace ExactPatternStream.HashProof

theorem frame_digits_encode (q w tag first second alpha beta : Nat)
    (t u v a b shift : BitVec w) (hw : 3 ≤ w) (width : 4*q+2 ≤ w)
    (htag : tag ≤ 2) (hf : first < 2^q) (hs : second < 2^q) (ha : alpha < 2^q) (hb : beta < 2^q)
    (rt : t.toNat=tag) (ru : 0< tag → u.toNat=first) (rv : tag=2 → v.toNat=second)
    (ra : a.toNat=alpha) (rb : b.toNat=beta) (rshift : shift.toNat=q)
    (noneFirst : tag=0 → first=0) (noneSecond : tag<2 → second=0) :
    let unit : BitVec w := 1
    let two := unit+unit
    let a₁ := u * ((t+unit) >>> unit.toNat)
    let a₂ := v * (t >>> unit.toNat)
    let z₁ := a + (b <<< shift.toNat)
    let z₂ := a₂ + (z₁ <<< shift.toNat)
    let z₃ := a₁ + (z₂ <<< shift.toNat)
    (t + (z₃ <<< two.toNat)).toNat=frameDigits q tag first second alpha beta := by
  have p4 : (4:Nat) < 2^w := Nat.lt_of_lt_of_le (by decide : 4 < 2^3)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1<2^w by omega)
  have two : ((1:BitVec w).toNat+(1:BitVec w).toNat)%2^w=2 := by
    rw [one]
    exact Nat.mod_eq_of_lt (by omega)
  have flagFirst : ((t+1) >>> (1:BitVec w).toNat).toNat=if 0< tag then 1 else 0 := by
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_add,one,rt,Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
    simp only [Nat.reducePow]
    split <;> omega
  have flagSecond : (t >>> (1:BitVec w).toNat).toNat=if tag=2 then 1 else 0 := by
    rw [BitVec.toNat_ushiftRight,one,rt,Nat.shiftRight_eq_div_pow]
    simp only [Nat.reducePow]
    split <;> omega
  have firstExact : (u*((t+1) >>> (1:BitVec w).toNat)).toNat=first := by
    rw [BitVec.toNat_mul,flagFirst]
    split <;> rename_i h
    · rw [Nat.mul_one,Nat.mod_eq_of_lt u.isLt,ru h]
    · simp [noneFirst (by omega)]
  have secondExact : (v*(t >>> (1:BitVec w).toNat)).toNat=second := by
    rw [BitVec.toNat_mul,flagSecond]
    split <;> rename_i h
    · rw [Nat.mul_one,Nat.mod_eq_of_lt v.isLt,rv h]
    · simp [noneSecond (by omega)]
  have packed := Nat.lt_of_lt_of_le (frame_digits_fit q tag first second alpha beta (by omega) hf hs ha hb)
    (Nat.pow_le_pow_right (by decide) width)
  have eq : tag+(first+(second+(alpha+beta*2^q)*2^q)*2^q)*4=frameDigits q tag first second alpha beta := by
    rw [frameDigits,Nat.mul_comm beta,Nat.mul_comm (alpha+2^q*beta),
      Nat.mul_comm (second+2^q*(alpha+2^q*beta)),Nat.mul_comm (_+_)]
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    two,rshift,ra,rb,rt,firstExact,secondExact,Nat.add_mod_mod,Nat.mod_mul_mod,
    Nat.reducePow,eq,Nat.mod_eq_of_lt packed]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameEncode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem projection_frame_encode {w p q : ℕ} (hw : 3≤ w) (width : 4*q+2≤ w)
    (cap : p≤2^q) (f : ProjectionFrame) (fit : f.Fits p)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0) (pending : PendingAt c f)
    (q12 : (c.mem 12).toNat=q) (a4 : (c.mem 4).toNat=f.alpha) (b5 : (c.mem 5).toNat=f.beta)
    (emptyFirst : f.count=0 → f.first=0) (emptySecond : f.count<2 → f.second=0) :
    ((run encodeFrameCode ω c 15).mem 15).toNat=packedFrameValue q f := by
  have encoded := frame_digits_encode q w f.count f.first f.second f.alpha f.beta
    (c.mem 9) (c.mem 1) (c.mem 2) (c.mem 4) (c.mem 5) (c.mem 12) hw width
    fit.count_le (fit.first_lt.trans_le cap) (fit.second_lt.trans_le cap)
    (fit.alpha_lt.trans_le cap) (fit.beta_lt.trans_le cap) pending.1 pending.2.1 pending.2.2
    a4 b5 q12 emptyFirst emptySecond
  rw [show 15=encodeFrameCode.length by rfl,own_instruction_fold ω encodeFrameCode c pc (by decide)]
  simpa [encodeFrameCode,localInstruction,atBase,step,Config.assign,Function.update,packedFrameValue] using encoded

end ExactPatternStream.HashProof
end

/- Stage.StoreFrame -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem step_frame {w a : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (h : a∉addresses Q c) : (step Q ω c).mem a=c.mem a := by
  cases hi : Q[c.pc]? with
  | none => simp [step,hi]
  | some I =>
    cases I <;> simp_all [step,addresses,destination,Config.assign,Function.update]
    all_goals split <;> simp_all [Config.assign,addresses,destination,Function.update] <;> grind

theorem run_frame {w a : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (t : ℕ) (avoid : ∀ j< t,a∉addresses Q (run Q ω c j)) :
    (run Q ω c t).mem a=c.mem a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ,step_frame _ _ _ (avoid t (by omega))]
    exact ih (fun j hj=> avoid j (by omega))

theorem run_within_frame {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (R : Finset ℕ) (bound : ∀ I∈Q,WritesWithin R I) (a : ℕ) (ha : a∉R) (t : ℕ) :
    (run Q ω c t).mem a=c.mem a := by
  apply run_frame
  intro j _
  let q:=run Q ω c j
  change a∉addresses Q q
  cases h : Q[q.pc]? with
  | none => simp [addresses,h,destination]
  | some I =>
    have inside:=bound I (List.mem_of_getElem? h)
    cases I <;> simp_all [addresses,h,destination,WritesWithin]
    all_goals first | grind | split <;> simp_all <;> grind

end ExactPatternStream.PackedRAM
end

/- Stage.PackedProjectionRound -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92PackedProjectionRound_get_fall (I : Instr) (hi : I∈getFieldCode) : FallThrough I := by
  obtain ⟨i,h,rfl⟩:=List.mem_iff_getElem.mp hi
  change i<16 at h
  interval_cases i <;> simp [getFieldCode,FallThrough]

private theorem lemma92PackedProjectionRound_decode_fall (I : Instr) (hi : I∈decodeFrameCode) : FallThrough I := by
  obtain ⟨i,h,rfl⟩:=List.mem_iff_getElem.mp hi
  change i<16 at h
  interval_cases i <;> simp [decodeFrameCode,FallThrough]

private theorem lemma92PackedProjectionRound_get_writes (I : Instr) (hi : I∈getFieldCode) : WritesWithin (Finset.Icc 1 10) I := by
  obtain ⟨i,h,rfl⟩:=List.mem_iff_getElem.mp hi
  change i<16 at h
  interval_cases i <;> simp [getFieldCode,WritesWithin]

private theorem lemma92PackedProjectionRound_decode_writes (I : Instr) (hi : I∈decodeFrameCode) : WritesWithin lemma92PackedProjectionRound_decoderWrites I := by
  obtain ⟨i,h,rfl⟩:=List.mem_iff_getElem.mp hi
  change i<16 at h
  interval_cases i <;> simp [decodeFrameCode,lemma92PackedProjectionRound_decoderWrites,WritesWithin]

private theorem lemma92PackedProjectionRound_stage_writes (I : Instr) (hi : I∈projectionStageCode) : WritesWithin lemma92PackedProjectionRound_projectionWrites I := by
  obtain ⟨i,h,rfl⟩:=List.mem_iff_getElem.mp hi
  change i<21 at h
  interval_cases i <;> simp [projectionStageCode,lemma92PackedProjectionRound_projectionWrites,WritesWithin]

private theorem lemma92PackedProjectionRound_get_here (i : ℕ) (hi : i< getFieldCode.length) :
    packedRoundCode[0+i]?=getFieldCode[i]? := by
  change i<16 at hi
  interval_cases i <;> rfl

private theorem lemma92PackedProjectionRound_decode_here (i : ℕ) (hi : i< decodeFrameCode.length) :
    packedRoundCode[16+i]?=decodeFrameCode[i]? := by
  simpa only [packedRoundCode,List.append_assoc,show getFieldCode.length=16 by rfl] using
    inline_append getFieldCode decodeFrameCode (projectionStageCode.map (offsetInstr 32)) i hi

private theorem lemma92PackedProjectionRound_stage_here : AtBoundary packedRoundCode projectionStageCode 32 projectionStageCode.length := by
  intro i hi
  change i<21 at hi
  interval_cases i <;> rfl

private theorem lemma92PackedProjectionRound_atBase_zero {w : ℕ} (c : Config w) : atBase 0 c=c := by
  cases c
  simp [atBase]

private theorem lemma92PackedProjectionRound_unbase {w b : ℕ} (c : Config w) (pc : c.pc=b) :
    atBase b {c with pc:=0}=c := by
  cases c
  simp_all [atBase]

theorem packed_round_read_value {w base offset p q : ℕ} (hw : 0< w) (width : 4*q+2≤ w)
    (cap : p≤2^q) (f : ProjectionFrame) (fit : f.Fits p)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (idx : (c.mem 1).toNat=offset) (wordWidth : (c.mem 2).toNat=w) (arena : (c.mem 3).toNat=base)
    (fieldWidth : (c.mem 4).toNat=4*q+2) (safe : 11≤ base) (addr : base+offset/w+1<2^w)
    (stored : PackedRoundAt c base offset q f) :
    ((run getFieldCode ω c 16).mem 7).toNat=packedFrameValue q f := by
  have size := packed_frame_value_fits f fit cap
  have sizeW := size.trans_le (Nat.pow_le_pow_right (by decide) width)
  have word : (run getFieldCode ω c 16).mem 7=BitVec.ofNat w (packedFrameValue q f) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [packed_field_read hw width ω c pc idx wordWidth arena fieldWidth safe addr]
    have val : (BitVec.ofNat w (packedFrameValue q f)).toNat=packedFrameValue q f :=
      Nat.mod_eq_of_lt sizeW
    change _=((BitVec.ofNat w (packedFrameValue q f)).toNat).testBit j
    rw [val]
    split_ifs with h
    · exact stored j h
    · symm
      exact Nat.testBit_lt_two_pow
        (size.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sizeW]

attribute [local irreducible] DynBrooks.run

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in

theorem packed_round_step {w p q base offset : ℕ} (hw : 3≤ w) (width : 4*q+2≤ w)
    (cap : p≤2^q) (mulCap : p*p≤2^w) (f : ProjectionFrame) (fit : f.Fits p)
    (x : ℕ) (hx : x< p) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (idx : (c.mem 1).toNat=offset) (wordWidth : (c.mem 2).toNat=w) (arena : (c.mem 3).toNat=base)
    (fieldWidth : (c.mem 4).toNat=4*q+2) (q12 : (c.mem 12).toNat=q)
    (inp : (c.mem 22).toNat=x) (prime : (c.mem 23).toNat=p)
    (safe : 11≤ base) (addr : base+offset/w+1<2^w) (stored : PackedRoundAt c base offset q f) :
    ∃ t≤45, let d:=run packedRoundCode ω c t
      d.pc=53 ∧ PendingAt d (frameAction p f x).1 ∧ emittedAt d (frameAction p f x).2 ∧
        d.mem 12=c.mem 12 ∧ (d.mem 4).toNat=f.alpha ∧ (d.mem 5).toNat=f.beta := by
  let g:=run getFieldCode ω c 16
  obtain ⟨get,gpc⟩:=inline_block ω lemma92PackedProjectionRound_get_here lemma92PackedProjectionRound_get_fall c pc 16 (by decide)
  rw [lemma92PackedProjectionRound_atBase_zero,lemma92PackedProjectionRound_atBase_zero] at get
  let s : Config w:={g with pc:=0}
  have gbase : atBase 16 s=g := lemma92PackedProjectionRound_unbase g gpc
  have keep (i : ℕ) (hi : 10 < i) : g.mem i=c.mem i := by
    exact run_within_frame getFieldCode ω c (Finset.Icc 1 10) lemma92PackedProjectionRound_get_writes i
      (fun written=> hi.not_ge (Finset.mem_Icc.mp written).2) 16
  have gword : (s.mem 7).toNat=packedFrameValue q f :=
    packed_round_read_value (by omega) width cap f fit ω c pc idx wordWidth arena fieldWidth safe addr stored
  have gwidth : (s.mem 12).toNat=q := (congrArg BitVec.toNat (keep 12 (by decide))).trans q12
  obtain ⟨decode,decpc⟩:=inline_block ω lemma92PackedProjectionRound_decode_here lemma92PackedProjectionRound_decode_fall s rfl 16 (by decide)
  rw [gbase] at decode
  let r:=run decodeFrameCode ω s 16
  let m:=atBase 16 r
  have mpc : m.pc=32 := by change 16+r.pc=32; rw [decpc]
  let start : Config w:={m with pc:=0}
  have mbase : atBase 32 start=m := lemma92PackedProjectionRound_unbase m mpc
  obtain ⟨cnt,first,second,alpha,beta,inreg,modreg⟩:=
    projection_frame_decode hw (by omega) cap f fit ω s rfl gword gwidth
  have pending : PendingAt start f := ⟨cnt,fun _=> first,fun _=> second⟩
  have input' : (start.mem 3).toNat=x :=
    (congrArg BitVec.toNat (inreg.trans (keep 22 (by decide)))).trans inp
  have modulus' : (start.mem 6).toNat=p :=
    (congrArg BitVec.toNat (modreg.trans (keep 23 (by decide)))).trans prime
  obtain ⟨j,jbound,exit,next,out,_,_,_⟩:=stage_refines_frame (by omega) ω start rfl f x
    fit.count_le pending input' alpha beta modulus' hx fit.alpha_lt fit.beta_lt fit.first_lt fit.second_lt mulCap
  let d:=run projectionStageCode ω start j
  have endpc : d.pc=projectionStageCode.length := exit
  obtain ⟨l,hle,refineStage,_⟩:=inline_to_end lemma92PackedProjectionRound_stage_here ω start d j rfl endpc
  rw [mbase] at refineStage
  have invariant (a : ℕ) (ha : a∉lemma92PackedProjectionRound_projectionWrites) : d.mem a=start.mem a :=
    run_within_frame projectionStageCode ω start lemma92PackedProjectionRound_projectionWrites lemma92PackedProjectionRound_stage_writes a ha j
  have decoderKeep : start.mem 12=s.mem 12 := by
    change r.mem 12=s.mem 12
    exact run_within_frame decodeFrameCode ω s lemma92PackedProjectionRound_decoderWrites lemma92PackedProjectionRound_decode_writes 12 (by decide) 16
  refine ⟨(16+16)+l,by omega,?_⟩
  rw [run_add,run_add,get,decode]
  change (run packedRoundCode ω m l).pc=53 ∧ _
  rw [refineStage]
  refine ⟨?_,next,out,(invariant 12 (by decide)).trans (decoderKeep.trans (keep 12 (by decide))),
    (congrArg BitVec.toNat (invariant 4 (by decide))).trans alpha,
    (congrArg BitVec.toNat (invariant 5 (by decide))).trans beta⟩
  change 32+(run projectionStageCode ω start j).pc=53
  rw [exit]

private theorem lemma92PackedProjectionRound_round_writes (I : Instr) (h : I∈packedRoundCode) : WritesWithin (Finset.Icc 1 16) I := by
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  change i<53 at hi
  interval_cases i <;>
    simp [packedRoundCode,getFieldCode,decodeFrameCode,projectionStageCode,offsetInstr,WritesWithin]

theorem packed_round_workspace {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run packedRoundCode ω c t).written ⊆ Finset.Icc 1 16 ∪ c.written := by
  apply run_within
  · intro I h
    have bound:=lemma92PackedProjectionRound_round_writes I h
    cases I <;> simp only [WritesWithin] at bound ⊢
    all_goals first | exact Finset.mem_union_left _ bound | exact bound
  · exact Finset.subset_union_right

theorem packed_round_frame {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t r : ℕ) (hr : 16 < r) :
    (run packedRoundCode ω c t).mem r=c.mem r :=
  run_within_frame packedRoundCode ω c (Finset.Icc 1 16) lemma92PackedProjectionRound_round_writes r
    (fun written=> hr.not_ge (Finset.mem_Icc.mp written).2) t

end ExactPatternStream.HashProof
end

/- Stage.HashReaderFieldCharge -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92HashReaderFieldCharge_guard_addresses {w base bits i : ℕ} (hw : 0 < w) (hi : i ≤ bits) :
    base+i/w ∈ footprint (base+2) bits w ∧ base+i/w+1 ∈ footprint (base+2) bits w := by
  have leq : i/w ≤ (bits+w-1)/w := Nat.div_le_div_right (by omega)
  simp only [footprint,Finset.mem_range]
  omega

theorem packed_field_charge {w base bits i : ℕ} (hw : 0 < w) (hi : i ≤ bits)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0) (ix : (c.mem 1).toNat=i)
    (sw : (c.mem 2).toNat=w) (bs : (c.mem 3).toNat=base)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w)
    (old : c.written ⊆ footprint (base+2) bits w) (t : ℕ) (ht : t ≤ 26) :
    spaceBits w (run putFieldCode ω c t) ≤ bits+(base+3)*w := by
  apply charged_bits (base:=base+2)
  apply (run_written_mono _ _ _ ht).trans
  obtain ⟨here,there⟩:=lemma92HashReaderFieldCharge_guard_addresses (base:=base) hw hi
  have reg (r : ℕ) (hr : r < 16) : r ∈ footprint (base+2) bits w := by
    apply Finset.mem_range.mpr
    exact (hr.trans_le safe).trans_le ((Nat.le_add_right base 2).trans (Nat.le_add_right _ _))
  have one : (BitVec.ofNat w 1).toNat=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have address : (c.mem 3+c.mem 1/c.mem 2).toNat=base+i/w := by
    simp [BitVec.toNat_add,BitVec.toNat_udiv,bs,ix,sw,Nat.mod_eq_of_lt (show base+i/w<2^w by omega)]
  have next : (c.mem 3+c.mem 1/c.mem 2+1).toNat=base+i/w+1 := by
    rw [BitVec.toNat_add,address]; simp [one,Nat.mod_eq_of_lt cap]
  have nextNat : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat+1)%2^w=base+i/w+1 := by
    rw [bs,ix,sw,Nat.mod_eq_of_lt cap]
  have regDisj (r : ℕ) (hr : r < 16) : r≠base+i/w :=
    (hr.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have regDisj' (r : ℕ) (hr : r < 16) : base+i/w≠r := Ne.symm (regDisj r hr)
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,
    BitVec.udiv_eq,address,next,nextNat,regDisj,regDisj',Nat.mod_eq_of_lt cap,
    Finset.insert_subset_iff,here,there,reg,old]

end ExactPatternStream.HashProof
end

/- Stage.PackedProjectionWriteback -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92PackedProjectionWriteback_encode_fall (I : Instr) (h : I∈encodeFrameCode) : FallThrough I := by
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  change i<15 at hi
  interval_cases i <;> simp [encodeFrameCode,FallThrough]

private theorem lemma92PackedProjectionWriteback_args_fall (I : Instr) (h : I∈lemma92PackedProjectionWriteback_roundStoreArgs) : FallThrough I := by
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  change i<7 at hi
  interval_cases i <;> simp [lemma92PackedProjectionWriteback_roundStoreArgs,FallThrough]

private theorem lemma92PackedProjectionWriteback_put_fall (I : Instr) (h : I∈putFieldCode) : FallThrough I := by
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  change i<26 at hi
  interval_cases i <;> simp [putFieldCode,FallThrough]

private theorem lemma92PackedProjectionWriteback_encode_writes (I : Instr) (h : I∈encodeFrameCode) : WritesWithin lemma92PackedProjectionWriteback_encodeWrites I := by
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  change i<15 at hi
  interval_cases i <;> simp [encodeFrameCode,lemma92PackedProjectionWriteback_encodeWrites,WritesWithin]

private theorem lemma92PackedProjectionWriteback_prefix_writes (I : Instr) (h : I∈encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs) :
    WritesWithin (Finset.range 30) I := by
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  change i<22 at hi
  interval_cases i <;> simp [encodeFrameCode,lemma92PackedProjectionWriteback_roundStoreArgs,WritesWithin]

private theorem lemma92PackedProjectionWriteback_args_spec {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (h : c.pc=0) :
    let d:=run lemma92PackedProjectionWriteback_roundStoreArgs ω c 7
    d.mem 1=c.mem 24 ∧ d.mem 2=c.mem 25 ∧ d.mem 3=c.mem 26 ∧ d.mem 4=c.mem 27 ∧
      d.mem 15=c.mem 15 ∧ d.mem 28=c.mem 7 ∧ d.mem 29=c.mem 8 ∧ d.mem 17=c.mem 9 := by
  rw [show 7=lemma92PackedProjectionWriteback_roundStoreArgs.length by rfl,own_instruction_fold ω lemma92PackedProjectionWriteback_roundStoreArgs c h (by decide)]
  simp [lemma92PackedProjectionWriteback_roundStoreArgs,localInstruction,atBase,step,Config.assign,Function.update]

private theorem lemma92PackedProjectionWriteback_rebase {w b : ℕ} (c : Config w) (pc : c.pc=b) :
    atBase b {c with pc:=0}=c := by
  cases c
  simp_all [atBase]

private theorem lemma92PackedProjectionWriteback_no_base {w : ℕ} (c : Config w) : atBase 0 c=c := by
  cases c
  simp [atBase]

private theorem lemma92PackedProjectionWriteback_fetch_encode (i : ℕ) (hi : i< encodeFrameCode.length) :
    packedRoundStoreCode[0+i]?=encodeFrameCode[i]? := by
  simpa [packedRoundStoreCode,List.append_assoc] using
    inline_append [] encodeFrameCode (lemma92PackedProjectionWriteback_roundStoreArgs++putFieldCode) i hi

private theorem lemma92PackedProjectionWriteback_fetch_args (i : ℕ) (hi : i< lemma92PackedProjectionWriteback_roundStoreArgs.length) :
    packedRoundStoreCode[15+i]?=lemma92PackedProjectionWriteback_roundStoreArgs[i]? := by
  simpa only [packedRoundStoreCode,List.append_assoc,show encodeFrameCode.length=15 by rfl] using
    inline_append encodeFrameCode lemma92PackedProjectionWriteback_roundStoreArgs putFieldCode i hi

private theorem lemma92PackedProjectionWriteback_fetch_store (i : ℕ) (hi : i< putFieldCode.length) :
    packedRoundStoreCode[22+i]?=putFieldCode[i]? := by
  simpa only [packedRoundStoreCode,List.append_assoc,show (encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs).length=22 by rfl,
    List.append_nil] using inline_append (encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs) putFieldCode [] i hi

attribute [local irreducible] DynBrooks.run

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
theorem packed_round_writeback {w p q base offset : ℕ} (hw : 3≤ w) (width : 4*q+2≤ w)
    (cap : p≤2^q) (f : ProjectionFrame) (fit : f.Fits p)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0) (pending : PendingAt c f)
    (q12 : (c.mem 12).toNat=q) (a4 : (c.mem 4).toNat=f.alpha) (b5 : (c.mem 5).toNat=f.beta)
    (emptyFirst : f.count=0 → f.first=0) (emptySecond : f.count<2 → f.second=0)
    (offsetReg : (c.mem 24).toNat=offset) (widthReg : (c.mem 25).toNat=w)
    (baseReg : (c.mem 26).toNat=base) (fieldReg : (c.mem 27).toNat=4*q+2)
    (safe : 30≤ base) (address : base+offset/w+1<2^w) :
    let d:=run packedRoundStoreCode ω c 48
    d.pc=48 ∧ PackedRoundAt d base offset q f ∧ d.mem 28=c.mem 7 ∧ d.mem 29=c.mem 8 ∧ (d.mem 17).toNat=f.count ∧
      (∀ k, k< offset ∨ offset+4*q+2≤ k → readBit d.mem base k=readBit c.mem base k) ∧
      (∀ r,24 ≤ r → r≠28 → r≠29 → r< base → d.mem r=c.mem r) ∧
      (∀ clock≤48,(run packedRoundStoreCode ω c clock).written⊆
        c.written∪(Finset.range 30∪putFieldCells base offset w)) ∧
      ∀ bits t, t≤48 → offset≤ bits → c.written⊆footprint (base+2) bits w →
        spaceBits w (run packedRoundStoreCode ω c t)≤ bits+(base+3)*w := by
  let e:=run encodeFrameCode ω c 15
  obtain ⟨encode,encodePC⟩:=inline_block ω lemma92PackedProjectionWriteback_fetch_encode lemma92PackedProjectionWriteback_encode_fall c pc 15 (by decide)
  rw [lemma92PackedProjectionWriteback_no_base,lemma92PackedProjectionWriteback_no_base] at encode
  let e₀ : Config w:={e with pc:=0}
  have at_e : atBase 15 e₀=e := lemma92PackedProjectionWriteback_rebase _ encodePC
  obtain ⟨args,argsPC⟩:=inline_block ω lemma92PackedProjectionWriteback_fetch_args lemma92PackedProjectionWriteback_args_fall e₀ rfl 7 (by decide)
  rw [at_e] at args
  let a:=run lemma92PackedProjectionWriteback_roundStoreArgs ω e₀ 7
  let prefRun:=atBase 15 a
  let a₀ : Config w:={prefRun with pc:=0}
  have rebased : atBase 22 a₀=prefRun := by
    have at22 : prefRun.pc=22 := by change 15+a.pc=22; rw [argsPC]
    exact lemma92PackedProjectionWriteback_rebase prefRun at22
  obtain ⟨finish,finishPC⟩:=inline_block ω lemma92PackedProjectionWriteback_fetch_store lemma92PackedProjectionWriteback_put_fall a₀ rfl 26 (by decide)
  rw [rebased] at finish
  have runAll : run packedRoundStoreCode ω c 48=atBase 22 (run putFieldCode ω a₀ 26) := by
    rw [show 48=(15+7)+26 by rfl,run_add,run_add,encode,args,finish]
  obtain ⟨iReg,wReg,bReg,fReg,vReg,xReg,yReg,tagReg⟩:=lemma92PackedProjectionWriteback_args_spec ω e₀ rfl
  have keep (i : ℕ) (hi : i∉lemma92PackedProjectionWriteback_encodeWrites) : e.mem i=c.mem i :=
    run_within_frame encodeFrameCode ω c lemma92PackedProjectionWriteback_encodeWrites lemma92PackedProjectionWriteback_encode_writes i hi 15
  have iFit : (a₀.mem 1).toNat=offset :=
    (congrArg BitVec.toNat (iReg.trans (keep 24 (by decide)))).trans offsetReg
  have wFit : (a₀.mem 2).toNat=w :=
    (congrArg BitVec.toNat (wReg.trans (keep 25 (by decide)))).trans widthReg
  have bFit : (a₀.mem 3).toNat=base :=
    (congrArg BitVec.toNat (bReg.trans (keep 26 (by decide)))).trans baseReg
  have fFit : (a₀.mem 4).toNat=4*q+2 :=
    (congrArg BitVec.toNat (fReg.trans (keep 27 (by decide)))).trans fieldReg
  have encoded : (a₀.mem 15).toNat=packedFrameValue q f :=
    (congrArg BitVec.toNat vReg).trans
      (projection_frame_encode hw width cap f fit ω c pc pending q12 a4 b5 emptyFirst emptySecond)
  have mid : run (encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs) ω c 22=atBase 15 a := by
    obtain ⟨l,_⟩:=inline_block (P:=encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs) ω (base:=0) (Q:=encodeFrameCode)
      (fun i hi=> by simpa using inline_append [] encodeFrameCode lemma92PackedProjectionWriteback_roundStoreArgs i hi) lemma92PackedProjectionWriteback_encode_fall c pc 15 (by decide)
    rw [lemma92PackedProjectionWriteback_no_base,lemma92PackedProjectionWriteback_no_base] at l
    obtain ⟨rr,_⟩:=inline_block (P:=encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs) ω (base:=15) (Q:=lemma92PackedProjectionWriteback_roundStoreArgs)
      (fun i hi=> by simpa only [List.append_nil,show encodeFrameCode.length=15 from rfl] using inline_append encodeFrameCode lemma92PackedProjectionWriteback_roundStoreArgs [] i hi) lemma92PackedProjectionWriteback_args_fall e₀ rfl 7 (by decide)
    rw [at_e] at rr
    rw [show 22=15+7 by rfl,run_add,l,rr]
  have pref (r : ℕ) (hr : 30 ≤ r) : a₀.mem r=c.mem r := by
    have tr := run_within_frame (encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs) ω c (Finset.range 30) lemma92PackedProjectionWriteback_prefix_writes
      r (by simpa using (Nat.not_lt.mpr hr)) 22
    rw [mid] at tr
    exact tr
  have outputKeep (r : ℕ) (hr : 16 ≤ r) (hR : r< base) :
      (run putFieldCode ω a₀ 26).mem r=a₀.mem r := by
    rw [put_field_words (by omega : 0< w) width ω a₀ rfl iFit wFit bFit fFit (by omega) address r hr]
    have firstWord := Nat.le_add_right base (offset/w)
    simp [writeField,show r≠base+offset/w from by omega,show r≠base+offset/w+1 from by omega]
  rw [runAll]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 22+(run putFieldCode ω a₀ 26).pc=48
    rw [finishPC]
  · intro j hj
    change readBit (run putFieldCode ω a₀ 26).mem base (offset+j)=(packedFrameValue q f).testBit j
    rw [packed_field_write (by omega : 0< w) width ω a₀ rfl iFit wFit bFit fFit (by omega) address,
      if_pos (by omega : offset≤ offset+j ∧ offset+j< offset+(4*q+2)),Nat.add_sub_cancel_left]
    change (a₀.mem 15).toNat.testBit j=_
    rw [encoded]
  · exact (outputKeep _ (by decide) (by omega)).trans (xReg.trans (keep 7 (by decide)))
  · exact (outputKeep _ (by decide) (by omega)).trans (yReg.trans (keep 8 (by decide)))
  · exact (congrArg BitVec.toNat ((outputKeep 17 (by decide) (by omega)).trans
      (tagReg.trans (keep 9 (by decide))))).trans pending.1
  · intro k hk
    change readBit (run putFieldCode ω a₀ 26).mem base k=readBit c.mem base k
    rw [packed_field_write (by omega : 0< w) width ω a₀ rfl iFit wFit bFit fFit (by omega) address,
      if_neg (by omega : ¬(offset≤ k ∧ k< offset+(4*q+2)))]
    unfold readBit
    rw [pref _ (safe.trans (Nat.le_add_right _ _))]
  · intro r lower n28 n29 below
    have argsKeep : a.mem r=e₀.mem r := by
      apply run_within_frame lemma92PackedProjectionWriteback_roundStoreArgs ω e₀ {17,1,2,3,4,28,29}
      · intro I hI
        simp only [lemma92PackedProjectionWriteback_roundStoreArgs,List.mem_cons,List.not_mem_nil,or_false] at hI
        rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]
      · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        omega
    have encKeep := keep r (by
      simp only [lemma92PackedProjectionWriteback_encodeWrites,Finset.mem_insert,Finset.mem_singleton,not_or]
      omega)
    exact (outputKeep r (by omega) below).trans (argsKeep.trans encKeep)
  · intro clock bound
    let U := c.written ∪ (Finset.range 30 ∪ putFieldCells base offset w)
    have prefixBound (I : Instr) (member : I∈encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs) : WritesWithin U I := by
      have hr := lemma92PackedProjectionWriteback_prefix_writes I member
      cases I <;> simp only [WritesWithin] at hr ⊢
      all_goals first | exact hr | exact Finset.mem_union_right _ (Finset.mem_union_left _ hr)
    have before := run_within ω prefixBound c (show c.written⊆U from Finset.subset_union_left) 22
    rw [mid] at before
    have reach := inline_packed_field_store (Q:=putFieldCode) (entry:=0)
      (fun j _=> by rw [Nat.zero_add]) ω a₀ rfl (by omega) width iFit wFit bFit fFit (by omega) address
    obtain ⟨_,_,_,_,_,_,writes⟩ := reach
    have after := (writes 26 le_rfl).trans (Finset.union_subset before
      (show putFieldCells base offset w⊆U from Finset.subset_union_right.trans Finset.subset_union_right))
    apply (run_written_mono packedRoundStoreCode ω c bound).trans
    rw [runAll]
    exact after
  · intro bits t ht within prior
    have prefixFit : a₀.written⊆footprint (base+2) bits w := by
      have ok (I : Instr) (hI : I∈encodeFrameCode++lemma92PackedProjectionWriteback_roundStoreArgs) :
          WritesWithin (footprint (base+2) bits w) I := by
        have h:=lemma92PackedProjectionWriteback_prefix_writes I hI
        cases I <;> simp only [WritesWithin] at h ⊢
        all_goals first
          | exact h
          | exact Finset.mem_range.mpr ((Finset.mem_range.mp h).trans_le
            ((safe.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)))
      have yes := run_within ω ok c prior 22
      rw [mid] at yes
      exact yes
    have lastFit := packed_field_charge (by omega : 0< w) within ω a₀ rfl iFit wFit bFit (by omega)
      address prefixFit 26 le_rfl
    apply le_trans _ lastFit
    unfold spaceBits
    have relation := run_written_mono packedRoundStoreCode ω c ht
    rw [runAll] at relation
    exact Nat.mul_le_mul_left _ (Finset.card_le_card relation)

end ExactPatternStream.HashProof
end

/- Stage.HashReaderDispatch -/
section
namespace ExactPatternStream.HashProof

theorem push_words_length (p n : ℕ) (fs : List ProjectionFrame) (q : ℕ×ℕ) (x : ℕ) (hl : fs.length=n) :
    (pushWords p n (fs,q) x).1.length=n := by
  induction n generalizing fs q x with
  | zero => rfl
  | succ n ih =>
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      have ht : fs.length=n := Nat.succ.inj hl
      by_cases h0 : f.count=0
      · simp [pushWords,h0,ht]
      by_cases h1 : f.count=1
      · simp [pushWords,h0,h1,ht]
      let a := pushWords p n (fs,q) (coordinate p x f.alpha f.first)
      have ha : a.1.length=n := ih _ _ _ ht
      have hb := ih _ a.2 (coordinate p x f.beta f.second) ha
      simpa [pushWords,h0,h1,a,Prod.mk.eta] using congrArg Nat.succ hb

theorem dispatch_one (p n : ℕ) (fs pre : List ProjectionFrame) (q : ℕ×ℕ) (x : ℕ)
    (more : List (ℕ×ℕ)) (hlen : fs.length=n) :
    let initial : ProjectionDispatch := ⟨pre++fs,q,(pre.length,x)::more⟩
    let result := pushWords p n (fs,q) x
    ∃ t, (dispatch p)^[t] initial=⟨pre++result.1,result.2,more⟩ ∧
      ∀ u ≤ t, ((dispatch p)^[u] initial).jobs.length ≤ more.length+n+1 := by
  induction n generalizing fs pre q x more with
  | zero =>
    obtain rfl : fs=[] := List.length_eq_zero_iff.mp hlen
    refine ⟨1,by simp [dispatch,pushWords],?_⟩
    intro u hu
    interval_cases u <;> simp [dispatch]
  | succ n ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      have ht : fs.length=n := Nat.succ.inj hlen
      by_cases h0 : f.count=0
      · refine ⟨1,by simp [dispatch,pushWords,h0],?_⟩
        intro u hu
        interval_cases u <;> simp [dispatch,h0] <;> omega
      by_cases h1 : f.count=1
      · refine ⟨1,by simp [dispatch,pushWords,h0,h1],?_⟩
        intro u hu
        interval_cases u <;> simp [dispatch,h0,h1] <;> omega
      let next := pre++[{f with count:=0,first:=0,second:=0}]
      let y := coordinate p x f.alpha f.first
      let z := coordinate p x f.beta f.second
      let m := (next.length,z)::more
      let a := pushWords p n (fs,q) y
      let b := pushWords p n a z
      have ha : a.1.length=n := push_words_length p n fs q y ht
      obtain ⟨t1,e1,b1⟩:=ih fs next q y m ht
      obtain ⟨t2,e2,b2⟩:=ih a.1 next a.2 z more ha
      let start : ProjectionDispatch:=⟨pre++f::fs,q,(pre.length,x)::more⟩
      let child : ProjectionDispatch:=⟨next++fs,q,(next.length,y)::m⟩
      let sibling : ProjectionDispatch:=⟨next++a.1,a.2,(next.length,z)::more⟩
      have first : dispatch p start=child := by simp [start,dispatch,child,next,h0,h1,m,y,z]
      have left : (dispatch p)^[t1] child=sibling := e1
      have right : (dispatch p)^[t2] sibling=⟨next++b.1,b.2,more⟩ := by simpa [sibling,b] using e2
      have split (v : ℕ) : (dispatch p)^[v+(t1+1)] start=(dispatch p)^[v] sibling := by
        rw [Function.iterate_add_apply,Function.iterate_succ_apply,first,left]
      refine ⟨t2+(t1+1),?_,?_⟩
      · change (dispatch p)^[t2+(t1+1)] start=_
        rw [split,right]
        simp [pushWords,h0,h1,b,a,next,y,z]
      · intro u hu
        change ((dispatch p)^[u] start).jobs.length≤ _
        cases u with
        | zero => simp [start]
        | succ v =>
          by_cases hv : v ≤ t1
          · rw [Function.iterate_succ_apply,first]
            have H:=b1 v hv
            change ((dispatch p)^[v] child).jobs.length ≤ m.length+n+1 at H
            simp only [m,List.length_cons] at H
            omega
          · have he : v+1=(v-t1)+(t1+1) := by omega
            rw [he,split]
            have H:=b2 (v-t1) (by omega)
            change ((dispatch p)^[v-t1] sibling).jobs.length ≤ more.length+n+1 at H
            omega

end ExactPatternStream.HashProof
end

/- Stage.HashReaderStageBridge -/
section
namespace ExactPatternStream.HashProof
open DynBrooks

theorem action_fits {p x : ℕ} {f : ProjectionFrame} (fit : f.Fits p) (input : x < p) :
    (frameAction p f x).1.Fits p ∧ ∀ y ∈ (frameAction p f x).2,y < p := by
  obtain ⟨alpha,beta,tag,first,second⟩:=fit
  have pos : 0 < p := by omega
  by_cases h0 : f.count=0
  · simp only [frameAction,if_pos h0]
    exact ⟨⟨alpha,beta,Nat.le_succ 1,input,pos⟩,by simp⟩
  by_cases h1 : f.count=1
  · simp only [frameAction,if_neg h0,if_pos h1]
    exact ⟨⟨alpha,beta,Nat.le_refl 2,first,input⟩,by simp⟩
  simp only [frameAction,if_neg h0,if_neg h1]
  refine ⟨⟨alpha,beta,Nat.zero_le 2,pos,pos⟩,?_⟩
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl <;> exact Nat.mod_lt _ pos

end ExactPatternStream.HashProof
end

/- Stage.PackedProjectionUpdate -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92PackedProjectionUpdate_carry_values {w : ℕ} (d e : Config w) (xs : List ℕ)
    (first : d.mem 28=e.mem 7) (second : d.mem 29=e.mem 8)
    (emit : emittedAt e xs) : carriedAt d xs := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> simpa [carriedAt,emittedAt,first,second] using emit

private theorem lemma92PackedProjectionUpdate_read_here : AtBoundary packedRoundUpdateCode packedRoundCode 0 packedRoundCode.length := by
  intro i hi
  unfold packedRoundUpdateCode
  rw [Nat.zero_add,List.getElem?_append_left hi]
  change i<53 at hi
  interval_cases i <;> rfl

private theorem lemma92PackedProjectionUpdate_store_here :
    AtBoundary packedRoundUpdateCode packedRoundStoreCode 53 packedRoundStoreCode.length := by
  simpa [packedRoundUpdateCode,List.take_length,show packedRoundCode.length=53 by rfl] using
    atBoundary_append packedRoundCode packedRoundStoreCode [] packedRoundStoreCode.length le_rfl

private theorem lemma92PackedProjectionUpdate_frame_action_fields (p x : ℕ) (f : ProjectionFrame) :
    let g:=(frameAction p f x).1
    g.alpha=f.alpha ∧ g.beta=f.beta ∧ (g.count=0 → g.first=0) ∧ (g.count<2 → g.second=0) := by
  unfold frameAction
  split_ifs <;> simp

attribute [local irreducible] DynBrooks.run

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in

theorem packed_round_update {w p q base offset : ℕ} (hw : 3≤ w) (width : 4*q+2≤ w)
    (cap : p≤2^q) (mulCap : p*p≤2^w) (f : ProjectionFrame) (fit : f.Fits p)
    (x : ℕ) (hx : x< p) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (idx : (c.mem 1).toNat=offset) (wordWidth : (c.mem 2).toNat=w) (arena : (c.mem 3).toNat=base)
    (fieldWidth : (c.mem 4).toNat=4*q+2) (q12 : (c.mem 12).toNat=q)
    (inp : (c.mem 22).toNat=x) (prime : (c.mem 23).toNat=p)
    (savedIdx : (c.mem 24).toNat=offset) (savedWidth : (c.mem 25).toNat=w)
    (savedArena : (c.mem 26).toNat=base) (savedField : (c.mem 27).toNat=4*q+2)
    (safe : 30≤ base) (addr : base+offset/w+1<2^w) (stored : PackedRoundAt c base offset q f) :
    ∃ t≤93, let d:=run packedRoundUpdateCode ω c t
      d.pc=101 ∧ PackedRoundAt d base offset q (frameAction p f x).1 ∧ carriedAt d (frameAction p f x).2 ∧
        (d.mem 17).toNat=(frameAction p f x).1.count ∧
        (∀ k, k< offset ∨ offset+4*q+2≤ k → readBit d.mem base k=readBit c.mem base k) ∧
        (∀ r,24 ≤ r → r≠28 → r≠29 → r< base → d.mem r=c.mem r) ∧
        (∀ clock≤ t,(run packedRoundUpdateCode ω c clock).written⊆
          c.written∪(Finset.range 30∪putFieldCells base offset w)) ∧
        ∀ bits clock, clock≤ t → offset≤ bits → c.written⊆footprint (base+2) bits w →
          spaceBits w (run packedRoundUpdateCode ω c clock)≤ bits+(base+3)*w := by
  let g:=(frameAction p f x).1
  obtain ⟨newFit,_⟩:=action_fits fit hx
  obtain ⟨newA,newB,emptyFirst,emptySecond⟩:=lemma92PackedProjectionUpdate_frame_action_fields p x f
  obtain ⟨t,ht,loadedPC,next,emit,keepQ,readyA,readyB⟩:=
    packed_round_step hw width cap mulCap f fit x hx ω c pc idx wordWidth arena fieldWidth q12
      inp prime (by omega) addr stored
  let mid:=run packedRoundCode ω c t
  let entry : Config w:={mid with pc:=0}
  have base0 (z : Config w) : atBase 0 z=z := by cases z; simp [atBase]
  have origin : atBase 53 entry=mid := by
    change {mid with pc:=53}=mid
    rw [←loadedPC]
  obtain ⟨s,hs,readDone,_⟩:=inline_to_end lemma92PackedProjectionUpdate_read_here ω c mid t rfl loadedPC
  rw [base0,base0] at readDone
  have kept (r : ℕ) (hr : 16 < r) : entry.mem r=c.mem r :=
    packed_round_frame ω c t r hr
  obtain ⟨done,write,nextX,nextY,tag,frame,stable,used,charge⟩:=packed_round_writeback hw width cap g newFit ω entry rfl next
    ((congrArg BitVec.toNat keepQ).trans q12) (readyA.trans newA.symm) (readyB.trans newB.symm)
    emptyFirst emptySecond ((congrArg BitVec.toNat (kept 24 (by decide))).trans savedIdx)
    ((congrArg BitVec.toNat (kept 25 (by decide))).trans savedWidth)
    ((congrArg BitVec.toNat (kept 26 (by decide))).trans savedArena)
    ((congrArg BitVec.toNat (kept 27 (by decide))).trans savedField) safe addr
  let last:=run packedRoundStoreCode ω entry 48
  obtain ⟨r,hr,storeDone,_⟩:=inline_to_end lemma92PackedProjectionUpdate_store_here ω entry last 48 rfl done
  rw [origin] at storeDone
  refine ⟨s+r,by omega,?_⟩
  rw [run_add,readDone,storeDone]
  refine ⟨?_,write,lemma92PackedProjectionUpdate_carry_values _ mid _ nextX nextY emit,tag,?_,?_,?_,?_⟩
  · change 53+last.pc=101
    rw [show last.pc=48 from done]
  · intro k hk
    have old : readBit entry.mem base k=readBit c.mem base k := by
      unfold readBit
      rw [kept _ ((show 16< base by omega).trans_le (Nat.le_add_right _ _))]
    exact (frame k hk).trans old
  · intro r lo nextX nextY below
    exact (stable r lo nextX nextY below).trans (kept r (by omega))
  · intro clock hclock
    let U := c.written ∪ (Finset.range 30 ∪ putFieldCells base offset w)
    have before : entry.written⊆U := by
      apply (packed_round_workspace ω c t).trans
      apply Finset.union_subset _ Finset.subset_union_left
      intro i hi
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr
        ((Finset.mem_Icc.mp hi).2.trans_lt (by decide : 16<30))))
    have after := (used 48 le_rfl).trans (Finset.union_subset before
      (show Finset.range 30 ∪ putFieldCells base offset w⊆U from Finset.subset_union_right))
    apply (run_written_mono packedRoundUpdateCode ω c hclock).trans
    rw [run_add,readDone,storeDone]
    exact after
  · intro bits clock hclock inside prior
    have entryFit : entry.written⊆footprint (base+2) bits w := by
      apply (packed_round_workspace ω c t).trans
      intro k hk
      rcases Finset.mem_union.mp hk with a|a
      · have small := (Finset.mem_Icc.mp a).2
        exact Finset.mem_range.mpr ((small.trans_lt (by omega : 16< base+2)).trans_le (Nat.le_add_right _ _))
      · exact prior a
    have lastFit := charge bits 48 le_rfl inside entryFit
    apply le_trans _ lastFit
    unfold spaceBits
    have writes := run_written_mono packedRoundUpdateCode ω c hclock
    rw [run_add,readDone,storeDone] at writes
    exact Nat.mul_le_mul_left _ (Finset.card_le_card writes)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameJobDriver -/
section
namespace ExactPatternStream.HashProof

theorem projection_frame_lane_values_le {p cap : Nat} (pos : 0< p) (le : p≤ cap) :
    LaneValues cap (projectionFrameLane p) := by
  rintro ⟨frames,out⟩ i x y z hx emitted
  simp only [projectionFrameLane] at emitted
  cases h : frames.drop i with
  | nil => simp [h] at emitted
  | cons frame tail =>
    by_cases first : frame.count=0
    · simp [h,frameAction,first] at emitted
    by_cases second : frame.count=1
    · simp [h,frameAction,first,second] at emitted
    simp [h,frameAction,first,second] at emitted
    obtain ⟨ey,ez⟩:=emitted
    rw [←ey,←ez]
    exact ⟨Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) le,Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) le⟩

theorem projection_frame_lane_values (p : Nat) : LaneValues p (projectionFrameLane p) := by
  intro s i x a b hx emitted
  exact projection_frame_lane_values_le (Nat.zero_lt_of_lt hx) (Nat.le_refl _) s i x a b hx emitted

theorem projection_frame_lane_length (p : Nat) (s : ProjectionWords) (i x : Nat) :
    (projectionFrameLane p s i x).1.1.length=s.1.length := by
  unfold projectionFrameLane
  split
  · rfl
  · rename_i f tail drop
    have whole := congrArg List.length (List.take_append_drop i s.1)
    rw [drop] at whole
    simpa only [List.length_append,List.length_cons] using whole

theorem projection_frame_job_step (p d : Nat) (s : ProjectionJobs ProjectionWords)
    (length : s.state.1.length=d) :
    frameDispatchOf (projectionJobStep d (projectionFrameLane p) s)=dispatch p (frameDispatchOf s) := by
  rcases s with ⟨⟨frames,out⟩,_|⟨⟨i,x⟩,more⟩⟩
  · rfl
  change frames.length=d at length
  cases drop : frames.drop i with
  | nil => simp [projectionJobStep,projectionFrameLane,frameDispatchOf,dispatch,drop]
  | cons f tail =>
    have remaining := congrArg List.length drop
    simp only [List.length_drop,List.length_cons] at remaining
    have internal : i< d := by omega
    by_cases first : f.count=0
    · simp [projectionJobStep,projectionFrameLane,frameDispatchOf,dispatch,drop,frameAction,first]
    by_cases second : f.count=1
    · simp [projectionJobStep,projectionFrameLane,frameDispatchOf,dispatch,drop,frameAction,first,second]
    · simp [projectionJobStep,projectionFrameLane,frameDispatchOf,dispatch,drop,frameAction,first,second,internal]

private theorem lemma92ProjectionFrameJobDriver_projection_frame_job_step_length (p d : Nat) (s : ProjectionJobs ProjectionWords) :
    (projectionJobStep d (projectionFrameLane p) s).state.1.length=s.state.1.length := by
  rcases s with ⟨state,_|⟨⟨i,x⟩,more⟩⟩
  · rfl
  have len:=projection_frame_lane_length p state i x
  rcases action : projectionFrameLane p state i x with ⟨next,_|⟨y,z⟩⟩ <;>
    simpa only [projectionJobStep,action] using len

theorem projection_frame_job_run (p d t : Nat) (s : ProjectionJobs ProjectionWords)
    (length : s.state.1.length=d) :
    frameDispatchOf (projectionJobRun d (projectionFrameLane p) t s)=(dispatch p)^[t] (frameDispatchOf s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [projectionJobRun, Function.iterate_succ_apply,
      ih _ ((lemma92ProjectionFrameJobDriver_projection_frame_job_step_length p d s).trans length), projection_frame_job_step p d s length]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameBank -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_bank_update {w base origin q index : Nat} (c d : Config w)
    (fs : List ProjectionFrame) (f g : ProjectionFrame) (selected : fs[index]?=some f)
    (old : FrameBankAt c base origin q fs)
    (new : PackedRoundAt d base (origin+index*(4*q+2)) q g)
    (outside : ∀ j, j < origin+index*(4*q+2) ∨ origin+index*(4*q+2)+(4*q+2) ≤ j →
      readBit d.mem base j=readBit c.mem base j) :
    FrameBankAt d base origin q (fs.set index g) := by
  intro i h found
  by_cases eq : index=i
  · subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1] at found
    cases found
    exact new
  · rw [List.getElem?_set_ne eq] at found
    intro j hj
    have oldBit := old i h found j hj
    apply Eq.trans _ oldBit
    apply outside
    by_cases lo : i < index
    · have bound := Nat.mul_le_mul_right (4*q+2) (show i+1 ≤ index by omega)
      rw [Nat.succ_mul] at bound
      exact Or.inl (by omega)
    · have bound := Nat.mul_le_mul_right (4*q+2) (show index+1 ≤ i by omega)
      rw [Nat.succ_mul] at bound
      exact Or.inr (by omega)

theorem frame_lane_set {p i x : Nat} (fs : List ProjectionFrame) (out : Nat×Nat)
    (f : ProjectionFrame) (selected : fs[i]?=some f) :
    (projectionFrameLane p (fs,out) i x).1=(fs.set i (frameAction p f x).1,out) := by
  have drop : fs.drop i=f :: fs.drop (i+1) := by
    rw [List.drop_eq_getElem?_toList_append (i:=i),selected]
    rfl
  have setEq : fs.set i (frameAction p f x).1=fs.take i ++ (frameAction p f x).1 :: fs.drop (i+1) := by
    rw [List.set_eq_take_append_cons_drop]
    simp [(List.getElem?_eq_some_iff.mp selected).1]
  unfold projectionFrameLane
  rw [show (fs,out).1.drop i=f :: fs.drop (i+1) from drop,setEq]

theorem projection_frame_no_io {w : Nat} (ω : Nat→BitVec w) (c : Config w) (t : Nat) :
    let e := run packedRoundUpdateCode ω c t
    e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos := by
  have allQuiet : packedRoundUpdateCode.all lemma92ProjectionFrameBank_projectionQuiet=true := by decide
  have one (a : Config w) : (step packedRoundUpdateCode ω a).input=a.input ∧
      (step packedRoundUpdateCode ω a).output=a.output ∧ (step packedRoundUpdateCode ω a).coinPos=a.coinPos := by
    cases fetch : packedRoundUpdateCode[a.pc]? with
    | none => simp [step,fetch]
    | some inst =>
      have good := List.all_eq_true.mp allQuiet inst (List.mem_of_getElem? fetch)
      cases inst <;> simp_all [step,lemma92ProjectionFrameBank_projectionQuiet,Config.assign]
      split <;> exact ⟨rfl,rfl,rfl⟩
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨a,b,k⟩ := one (run packedRoundUpdateCode ω c t)
    exact ⟨a.trans ih.1,b.trans ih.2.1,k.trans ih.2.2⟩

theorem packed_frame_bank_call {w p q base origin i : Nat} (hw : 3 ≤ w) (width : 4*q+2 ≤ w)
    (cap : p ≤ 2^q) (mulCap : p*p ≤ 2^w) (fs : List ProjectionFrame) (out : Nat×Nat)
    (f : ProjectionFrame) (found : fs[i]?=some f) (fit : f.Fits p) (x : Nat) (hx : x < p)
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=0)
    (stored : FrameBankAt c base origin q fs) :
    let off := origin+i*(4*q+2)
    (c.mem 1).toNat=off → (c.mem 2).toNat=w → (c.mem 3).toNat=base →
    (c.mem 4).toNat=4*q+2 → (c.mem 12).toNat=q → (c.mem 22).toNat=x → (c.mem 23).toNat=p →
    (c.mem 24).toNat=off → (c.mem 25).toNat=w → (c.mem 26).toNat=base →
    (c.mem 27).toNat=4*q+2 → 30 ≤ base → base+off/w+1 < 2^w →
    ∃ t ≤ 93, let d := run packedRoundUpdateCode ω c t
      d.pc=101 ∧ FrameBankAt d base origin q ((projectionFrameLane p (fs,out) i x).1.1) ∧
      carriedAt d (frameAction p f x).2 ∧ (d.mem 17).toNat=(frameAction p f x).1.count ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j, j < off ∨ off+4*q+2 ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      (∀ r,24 ≤ r → r≠28 → r≠29 → r < base → d.mem r=c.mem r) ∧
      (∀ clock ≤ t,(run packedRoundUpdateCode ω c clock).written⊆c.written∪(Finset.range 30∪putFieldCells base off w)) ∧
      ∀ bits clock, clock ≤ t → off ≤ bits → c.written⊆footprint (base+2) bits w →
        spaceBits w (run packedRoundUpdateCode ω c clock) ≤ bits+(base+3)*w := by
  intro off ix ww area fw shift input modulus six sw sa sf safe addr
  obtain ⟨t,limit,done,next,emit,tag,same,stable,used,charge⟩ :=
    packed_round_update hw width cap mulCap f fit x hx ω c pc ix ww area fw shift input modulus
      six sw sa sf safe addr (stored i f found)
  obtain ⟨ins,outs,coins⟩ := projection_frame_no_io ω c t
  refine ⟨t,limit,done,?_,emit,tag,ins,outs,coins,same,stable,used,charge⟩
  rw [frame_lane_set fs out f found]
  exact frame_bank_update c _ fs f _ found stored next (fun j hj=> same j (by simpa [off,Nat.add_assoc] using hj))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionInteriorValues -/
section
namespace ExactPatternStream.HashProof

theorem interior_job_values (p d i x : Nat) (fs : List ProjectionFrame) (out : Nat×Nat)
    (more : List (Nat×Nat)) (f : ProjectionFrame) (found : fs[i]?=some f)
    (inner : i < d) (fits : ∀ g∈fs,g.Fits p) (input : x < p) :
    let g := (frameAction p f x).1
    let emitted := (frameAction p f x).2
    let s := projectionJobStep d (projectionFrameLane p) ⟨(fs,out),(i,x)::more⟩
    s.state=(fs.set i g,out) ∧ s.state=(projectionFrameLane p (fs,out) i x).1 ∧
    s.state.1.length=fs.length ∧ (∀ h∈s.state.1,h.Fits p) ∧
    (g.count=0 → ∃ a b,emitted=[a,b] ∧ s.pending=(i+1,a)::(i+1,b)::more ∧ a < p ∧ b < p) ∧
    (g.count≠0 → emitted=[] ∧ s.pending=more) := by
  intro g emitted s
  have raw := fits f (List.mem_of_getElem? found)
  have capacity := action_fits raw input
  have drop : fs.drop i=f :: fs.drop (i+1) := by
    rw [List.drop_eq_getElem?_toList_append (i:=i),found]
    rfl
  let lane := projectionFrameLane p (fs,out) i x
  have stateEq : s.state=lane.1 := by
    change (projectionJobStep d (projectionFrameLane p) ⟨(fs,out),(i,x)::more⟩).state=_
    cases hl : projectionFrameLane p (fs,out) i x with
    | mk v e =>
      cases e with
      | none => simp [projectionJobStep,lane,hl]
      | some pr => cases pr; simp [projectionJobStep,lane,hl]
  have exactState := stateEq.trans (frame_lane_set fs out f found)
  refine ⟨exactState,stateEq,?_,?_,?_,?_⟩
  · rw [exactState]
    exact List.length_set ..
  · intro r hr
    rw [exactState] at hr
    rcases List.mem_or_eq_of_mem_set hr with old|eq
    · exact fits r old
    · exact eq ▸ capacity.1
  · intro zero
    by_cases h0 : f.count=0
    · simp [g,frameAction,h0] at zero
    by_cases h1 : f.count=1
    · simp [g,frameAction,h1] at zero
    let a := coordinate p x f.alpha f.first
    let b := coordinate p x f.beta f.second
    have send : emitted=[a,b] := by simp [emitted,frameAction,h0,h1,a,b]
    have scheduled : s.pending=(i+1,a)::(i+1,b)::more := by
      simp [s,projectionJobStep,projectionFrameLane,drop,frameAction,h0,h1,inner,a,b]
    exact ⟨a,b,send,scheduled,capacity.2 a (by change a ∈ emitted; rw [send]; simp),
      capacity.2 b (by change b ∈ emitted; rw [send]; simp)⟩
  · intro active
    by_cases h0 : f.count=0
    · simp [emitted,s,projectionJobStep,projectionFrameLane,drop,frameAction,h0]
    by_cases h1 : f.count=1
    · simp [emitted,s,projectionJobStep,projectionFrameLane,drop,frameAction,h1]
    · simp [g,frameAction,h0,h1] at active

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameCallSetup -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

set_option maxHeartbeats 1000000 in
theorem projection_frame_args {P : Program} {w base frameOrigin jobOrigin i stride x p q : Nat}
    (ω : Nat→BitVec w) (c : Config w)
    (code : ∀ j < projectionFrameArgs.length,P[c.pc+j]?=projectionFrameArgs[j]?.map Assignment.instr)
    (job : (c.mem 20).toNat=jobOrigin+i*stride) (word : (c.mem 21).toNat=w)
    (area : (c.mem 22).toNat=base) (field : (c.mem 23).toNat=stride)
    (input : (c.mem 16).toNat=x) (jbase : (c.mem 30).toNat=jobOrigin)
    (fbase : (c.mem 31).toNat=frameOrigin) (modulus : (c.mem 32).toNat=p)
    (strideEq : stride=4*q+2) (hw : 2 ≤ w) (cap : frameOrigin+i*stride < 2^w) (safe : 34 ≤ base) :
    let off := frameOrigin+i*stride
    let d := run P ω c 15
    d.pc=c.pc+15 ∧ (d.mem 1).toNat=off ∧ (d.mem 2).toNat=w ∧ (d.mem 3).toNat=base ∧
      (d.mem 4).toNat=stride ∧ (d.mem 12).toNat=q ∧ (d.mem 22).toNat=x ∧ (d.mem 23).toNat=p ∧
      (d.mem 24).toNat=off ∧ (d.mem 25).toNat=w ∧ (d.mem 26).toNat=base ∧ (d.mem 27).toNat=stride ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      d.mem 33=c.mem 17 ∧ d.written=c.written∪regCells projectionFrameArgs ∧
      (∀ j,readBit d.mem base j=readBit c.mem base j) ∧
      (∀ r∉regCells projectionFrameArgs,d.mem r=c.mem r) := by
  obtain ⟨pc,mem,ins,outs,coins,writes⟩ := reg_circuit P ω projectionFrameArgs c code
  let v := c.mem 31 + (c.mem 20-c.mem 30)
  have sub : c.mem 30 ≤ c.mem 20 := by rw [BitVec.le_def,jbase,job]; exact Nat.le_add_right _ _
  have index : v.toNat = frameOrigin+i*stride := by
    simp only [v,BitVec.toNat_add,BitVec.toNat_sub_of_le sub,fbase,jbase,job,Nat.add_sub_cancel_left,
      Nat.mod_eq_of_lt cap]
  have twoFit : 2 < 2^w := Nat.lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hw)
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1 < 2^w by omega)
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt twoFit]
  have qVal : (c.mem 23 >>> ((1:BitVec w)+1).toNat).toNat=q := by
    rw [BitVec.toNat_ushiftRight,two,field,strideEq,Nat.shiftRight_eq_div_pow]
    change (4*q+2)/4=q
    omega
  let d := run P ω c 15
  have keep (r : Nat) (out : r∉regCells projectionFrameArgs) : d.mem r=c.mem r := by
    change (run P ω c projectionFrameArgs.length).mem r=c.mem r
    rw [mem]
    exact regEval_preserves _ _ _ out
  have heap (j : Nat) : readBit d.mem base j=readBit c.mem base j := by
    unfold readBit
    rw [keep]
    have ge := safe.trans (Nat.le_add_right base (j/w))
    change base+j/w∉({33,10,10,12,24,24,25,26,27,1,2,3,4,22,23}:Finset Nat)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have saved : d.mem 33=c.mem 17 := by
    change (run P ω c projectionFrameArgs.length).mem 33=_
    rw [mem]
    change c.mem 17 ||| c.mem 17=_
    exact BitVec.or_self
  refine ⟨pc,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,ins,outs,coins,saved,writes,heap,keep⟩ <;>
    change ((run P ω c projectionFrameArgs.length).mem _).toNat = _ <;>
    rw [mem] <;>
    simp only [projectionFrameArgs,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update,ite_true,ite_false,reduceCtorEq,Nat.reduceEqDiff,BitVec.or_self] <;>
    first | exact qVal | exact index | exact word | exact area | exact field | exact input | exact modulus

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameCall -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem call_popped_frame {P : Program} {w p q base origin jobOrigin i entry : Nat}
    (code : FrameCallAt P entry) (hw : 3 ≤ w) (width : 4*q+2 ≤ w) (cap : p ≤ 2^q) (mulCap : p*p ≤ 2^w)
    (fs : List ProjectionFrame) (out : Nat×Nat) (f : ProjectionFrame)
    (found : fs[i]?=some f) (fit : f.Fits p) (x : Nat) (hx : x < p)
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry) (stored : FrameBankAt c base origin q fs)
    (job : (c.mem 20).toNat=jobOrigin+i*(4*q+2)) (word : (c.mem 21).toNat=w)
    (area : (c.mem 22).toNat=base) (field : (c.mem 23).toNat=4*q+2)
    (input : (c.mem 16).toNat=x) (jbase : (c.mem 30).toNat=jobOrigin)
    (fbase : (c.mem 31).toNat=origin) (modulus : (c.mem 32).toNat=p)
    (safe : 36 ≤ base) :
    let off := origin+i*(4*q+2)
    off < 2^w → base+off/w+1 < 2^w →
    ∃ t ≤ 108, let d:=run P ω c t
      d.pc=entry+116 ∧ FrameBankAt d base origin q ((projectionFrameLane p (fs,out) i x).1.1) ∧
      carriedAt d (frameAction p f x).2 ∧ (d.mem 17).toNat=(frameAction p f x).1.count ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j,j < off ∨ off+4*q+2 ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      (d.mem 24).toNat=off ∧ (d.mem 25).toNat=w ∧ (d.mem 26).toNat=base ∧
      (d.mem 27).toNat=4*q+2 ∧ d.mem 33=c.mem 17 ∧
      (∀ r,30 ≤ r → r≠33 → r < base → d.mem r=c.mem r) ∧
      (∀ clock ≤ t,(run P ω c clock).written⊆c.written∪(Finset.range 34∪putFieldCells base off w)) ∧
      ∀ bits clock, clock ≤ t → off ≤ bits → c.written⊆footprint (base+2) bits w →
        spaceBits w (run P ω c clock) ≤ bits+(base+3)*w := by
  intro off ixFit addr
  have setup := projection_frame_args ω c (by rw [pc]; exact code.args) job word area field input
    jbase fbase modulus rfl (by omega) ixFit (by omega)
  obtain ⟨atBody,ix,ww,ar,fw,q12,inp,modu,six,sw,sa,sf,ins,outs,coins,savedDepth,writes,heap,setupFrame⟩ := setup
  let a := run P ω c 15
  let b : Config w := {a with pc:=0}
  have place : atBase (entry+15) b=a := by
    have loc : a.pc=entry+15 := atBody.trans (congrArg (·+15) pc)
    change {a with pc := (entry+15)+0}=a
    simp [←loc]
  have bank : FrameBankAt b base origin q fs := by
    intro j g h k hk
    exact (heap _).trans (stored j g h k hk)
  obtain ⟨t,tBound,done,new,emits,tag,ib,ob,cb,fr,stable,used,charge⟩ := packed_frame_bank_call hw width cap mulCap fs out
    f found fit x hx ω b rfl bank ix ww ar fw q12 inp modu six sw sa sf (by omega) addr
  let z := run packedRoundUpdateCode ω b t
  have endAt : z.pc=packedRoundUpdateCode.length := done
  obtain ⟨steps,stepsBound,body,early⟩ := inline_to_end code.kernel ω b z t rfl endAt
  rw [place] at body early
  have hold (r : Nat) (lo : 24 ≤ r) (nx : r≠28) (ny : r≠29) (below : r < base) :
      z.mem r=b.mem r := stable r lo nx ny below
  have small : regCells projectionFrameArgs⊆{1,2,3,4,10,12,22,23,24,25,26,27,33} := by decide
  refine ⟨15+steps,by omega,?_⟩
  dsimp only
  rw [run_add,show run P ω (run P ω c 15) steps=atBase (entry+15) z from body]
  refine ⟨?_,new,?_,tag,ib.trans ins,ob.trans outs,cb.trans coins,fun j hj=>(fr j hj).trans (heap j),
    (congrArg BitVec.toNat (hold 24 (by decide) (by decide) (by decide) (by omega))).trans six,
    (congrArg BitVec.toNat (hold 25 (by decide) (by decide) (by decide) (by omega))).trans sw,
    (congrArg BitVec.toNat (hold 26 (by decide) (by decide) (by decide) (by omega))).trans sa,
    (congrArg BitVec.toNat (hold 27 (by decide) (by decide) (by decide) (by omega))).trans sf,
    (hold 33 (by decide) (by decide) (by decide) (by omega)).trans savedDepth,?_,?_,?_⟩
  · change entry+15+z.pc=entry+116
    rw [show z.pc=101 from done]
  · generalize he : (frameAction p f x).2=ys at emits ⊢
    rcases ys with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> exact emits
  · intro r lo not33 hi
    apply (hold r (by omega) (by omega) (by omega) hi).trans
    apply setupFrame
    intro h
    have hr := small h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    omega
  · intro clock hclock
    let U := c.written∪(Finset.range 34∪putFieldCells base off w)
    have regs : regCells projectionFrameArgs⊆Finset.range 34 := by decide
    have prior : a.written⊆U := by
      change (run P ω c 15).written⊆_
      rw [writes]
      exact Finset.union_subset Finset.subset_union_left ((regs.trans Finset.subset_union_left).trans Finset.subset_union_right)
    by_cases first : clock ≤ 15
    · exact (run_written_mono P ω c first).trans prior
    · have cut : clock=15+(clock-15) := by omega
      rw [cut,run_add]
      change (run P ω a (clock-15)).written ⊆ _
      rw [early _ (by omega)]
      apply (used _ (by omega)).trans
      exact Finset.union_subset prior ((Finset.union_subset_union_left (Finset.range_mono (by decide : 30 ≤ 34))).trans Finset.subset_union_right)
  · intro bits clock hclock inBounds prior
    have ok : a.written⊆footprint (base+2) bits w := by
      change (run P ω c 15).written ⊆ _
      rw [writes]
      refine Finset.union_subset prior ?_
      have small : regCells projectionFrameArgs ⊆ Finset.range 34 := by decide
      intro j hj
      have bound := Finset.mem_range.mp (small hj)
      apply Finset.mem_range.mpr
      exact (bound.trans_le (by omega : 34 ≤ base+2)).trans_le (Nat.le_add_right _ _)
    by_cases first : clock ≤ 15
    · exact charged_bits ((run_written_mono P ω c first).trans ok)
    · have cut : clock=15+(clock-15) := by omega
      rw [cut,run_add]
      have atClock := early (clock-15) (by omega)
      change spaceBits w (run P ω a (clock-15)) ≤ _
      rw [atClock]
      exact charge bits _ (by omega) inBounds ok

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobInterior -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem route_pending_frame {P : Program} {w d q base origin frames p entry frame empty i x : ℕ}
    (site : JobKernelHeadAt P entry frame empty) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (regs : JobLoopRegs c d q base origin frames p) (more : List (ℕ×ℕ)) (inner : i< d)
    (ord : orderedJobs d ((i,x)::more)) (bounded : boundedJobs ((i,x)::more))
    (fit : ∀ z∈((i,x)::more),z.2<2^q) (image : HeaderImage c base origin (packedJobBankImage d q ((i,x)::more)))
    (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base) (countFit : 2*(d+1)<2^w)
    (endFit : origin+d*(4*q+2)<2^w) (cap : base+(origin+d*(4*q+2))/w+1<2^w) :
    let off:=origin+i*(4*q+2)
    ∃ t,let z:=run P ω c t
      z.pc=frame ∧ PoppedJobRegs z d q base origin frames p i x ∧ HeaderImage z base origin (packedJobBankImage d q more) ∧
      (∀ j,readBit z.mem base j=if off≤ j ∧ j< off+(4*q+2) then
        (packedJobRecord q i more).testBit (j-off) else readBit c.mem base j) ∧
      z.mem 36=c.mem 36 ∧ z.mem 37=c.mem 37 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ∀ s≤ t,(run P ω c s).written⊆c.written∪jobKernelCells w base origin d q := by
  intro off
  obtain ⟨n,loc,val,addr,depth,bank,bits,orgA,framesA,pA,inA,outA,coinsA,keep,writes⟩ :=
    dispatch_projection_job site.dispatch ω c pc more ord bounded fit image regs.depth regs.originAt regs.word
      regs.area regs.stride regs.shift hw wide (by omega) countFit endFit cap
  let a:=run P ω c n
  have saved (j : ℕ) (notSearch : j∉jobSearchCells) (lo : 16< j) (hi : j< base) : a.mem j=c.mem j := by
    apply keep
    have lt:=hi.trans_le (Nat.le_add_right base (off/w))
    change j∉jobSearchCells∪insert 16 (putFieldCells base off w)
    simp only [Finset.mem_union,Finset.mem_insert,putFieldCells,Finset.mem_range,Finset.mem_singleton,not_or]
    exact ⟨notSearch,by omega,by omega,by omega,by omega⟩
  have saveNat (j : ℕ) (h1 : j∉jobSearchCells) (h2 : 16< j) (h3 : j< base) := congrArg BitVec.toNat (saved j h1 h2 h3)
  have dep : (a.mem 17).toNat=d := (saveNat 17 (by decide) (by decide) (by omega)).trans regs.depth
  let z : Config w :={a.assign 35 (a.mem 34-a.mem 17) with pc:=frame}
  have finish : run P ω a 2=z := by
    simpa only [if_pos inner] using (route_projection_job site.terminal ω a loc dep depth inner.le (by omega))
  have same (j : ℕ) (h : j≠35) : z.mem j=a.mem j := Function.update_of_ne h _ _
  have number (j : ℕ) (h : j≠35) := congrArg BitVec.toNat (same j h)
  have abi : PoppedJobRegs z d q base origin frames p i x :=
    ⟨(number 16 (by decide)).trans val,(number 17 (by decide)).trans dep,(number 20 (by decide)).trans addr,
     (number 21 (by decide)).trans ((saveNat _ (by decide) (by decide) (by omega)).trans regs.word),
     (number 22 (by decide)).trans ((saveNat _ (by decide) (by decide) (by omega)).trans regs.area),
     (number 23 (by decide)).trans ((saveNat _ (by decide) (by decide) (by omega)).trans regs.stride),
     (number 30 (by decide)).trans ((congrArg BitVec.toNat orgA).trans regs.originAt),
     (number 31 (by decide)).trans ((congrArg BitVec.toNat framesA).trans regs.framesAt),
     (number 32 (by decide)).trans ((congrArg BitVec.toNat pA).trans regs.modulus),(number 34 (by decide)).trans depth⟩
  have heap (j : ℕ) : readBit z.mem base j=readBit a.mem base j := by
    unfold readBit
    rw [same]
    have lo:=safe.trans (Nat.le_add_right base (j/w))
    omega
  have budget := (writes n le_rfl).trans (Finset.union_subset_union_right (job_dispatch_cells inner.le))
  have used : z.written⊆c.written∪jobKernelCells w base origin d q :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (by decide)),budget⟩
  refine ⟨n+2,?_⟩
  dsimp only
  rw [run_add,show run P ω (run P ω c n) 2=z from finish]
  exact ⟨rfl,abi,fun j hj=>(heap _).trans (bank j hj),fun j=>(heap j).trans (bits j),
    (same 36 (by decide)).trans (saved _ (by decide) (by decide) (by omega)),
    (same 37 (by decide)).trans (saved _ (by decide) (by decide) (by omega)),inA,outA,coinsA,
    fun s hs=>(run_written_mono P ω c hs).trans (by rw [run_add,show run P ω (run P ω c n) 2=z from finish]; exact used)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem single_job_image {w d q base origin x : ℕ} {c e : Config w}
    (old : HeaderImage c base origin (packedJobBankImage d q []))
    (bits : ∀ j,readBit e.mem base j=if origin≤ j ∧ j< origin+(4*q+2) then
      (1+4*x).testBit (j-origin) else readBit c.mem base j) :
    HeaderImage e base origin (packedJobBankImage d q [(0,x)]) := by
  apply (job_bank_image_iff e _).mpr
  intro i hi j hj
  rw [bits]
  cases i with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,if_pos ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩,Nat.add_sub_cancel_left]
    simp [packedJobRecord,jobsAt,frameDigits]
  | succ i =>
    have hi : 4*q+2≤(i+1)*(4*q+2) := by rw [Nat.succ_mul i (4*q+2)]; omega
    rw [if_neg (by omega),(job_bank_image_iff c _).mp old _ (by assumption) _ hj]
    simp [packedJobRecord,jobsAt]

theorem start_projection_job {P : Program} {w d q base origin frames p entry scan x : ℕ}
    (site : JobStartAt P entry scan) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (regs : JobLoopRegs c d q base origin frames p) (input : (c.mem 16).toNat=x)
    (fit : x<2^q) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (cap : base+origin/w+1<2^w) (old : HeaderImage c base origin (packedJobBankImage d q [])) :
    let z:=run P ω c 37
    z.pc=scan ∧ JobLoopRegs z d q base origin frames p ∧ HeaderImage z base origin (packedJobBankImage d q [(0,x)]) ∧
    (∀ j,readBit z.mem base j=if origin≤ j ∧ j< origin+(4*q+2) then (1+4*x).testBit (j-origin) else readBit c.mem base j) ∧
    z.mem 36=c.mem 36 ∧ z.mem 37=c.mem 37 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    ∀ t≤37,(run P ω c t).written⊆c.written∪jobKernelCells w base origin d q := by
  let a:=run P ω c 9
  obtain ⟨aPc,mem,inA,outA,coinsA,writesA⟩:=reg_circuit P ω jobStartOps c (by rw [pc]; exact site.args)
  have loc : a.pc=entry+9 := aPc.trans (congrArg (·+9) pc)
  change a.mem=regEval jobStartOps c.mem at mem
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have two : ((1:BitVec w)+1).toNat=2 := by
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt]
    exact (show 2<2^3 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have payload : 1+4*x<2^w := by
    have positive : 0<2^q := Nat.pow_pos (by decide)
    have bound:=(frame_digits_fit q 1 x 0 0 0 (by decide) fit positive positive positive).trans_le
      (Nat.pow_le_pow_right (by decide) wide)
    simpa [frameDigits] using bound
  have value : ((c.mem 16 <<< ((1:BitVec w)+1).toNat)+1).toNat=1+4*x := by
    rw [BitVec.toNat_add,one,BitVec.toNat_shiftLeft,two,input,Nat.shiftLeft_eq,show 2^2=4 from rfl,Nat.mul_comm x 4,
      Nat.mod_eq_of_lt (show 4*x<2^w by omega),Nat.mod_eq_of_lt (show 4*x+1<2^w by omega)]
    omega
  have args : (a.mem 15).toNat=1+4*x ∧ (a.mem 1).toNat=origin ∧ (a.mem 2).toNat=w ∧
      (a.mem 3).toNat=base ∧ (a.mem 4).toNat=4*q+2 ∧ a.mem 19=c.mem 12 := by
    rw [mem]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact value
    all_goals simp [jobStartOps,regEval,Assignment.apply,RegOp.eval,regs.originAt,regs.word,regs.area,regs.stride]
  obtain ⟨v,off,ww,ba,st,oldQ⟩:=args
  have keepA (j : ℕ) (hj : 19< j ∨ j=17) : a.mem j=c.mem j := by
    rw [mem]
    simp [jobStartOps,regEval,Assignment.apply,Function.update_of_ne,show j≠19 by omega,
      show j≠10 by omega,show j≠11 by omega,show j≠15 by omega,show j≠1 by omega,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega]
  let b:=run P ω a 26
  obtain ⟨atB,inB,outB,coinsB,bits,frame,writesB⟩:=inline_packed_field_store site.store ω a loc
    (by omega) wide off ww ba st (by omega) cap
  let op : Assignment := ⟨.or,12,19,19⟩
  have ret:=job_scan_return (ret:=scan) ω b op (by rw [show b.pc=entry+35 from atB]; exact site.restore)
    (by rw [show b.pc=entry+35 from atB]; exact site.back)
  let z : Config w := {b.assign 12 (b.mem 19) with pc:=scan}
  have finish : run P ω c 37=z := by
    change run P ω c ((9+26)+2)=_
    rw [run_add,run_add]
    simpa only [op,RegOp.eval,BitVec.or_self] using ret
  have saveB (j : ℕ) (lo : 16≤ j) (hi : j< base) : b.mem j=a.mem j := by
    apply frame
    have upper:=hi.trans_le (Nat.le_add_right base (origin/w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have kept (j : ℕ) (hj : 19< j ∨ j=17) (hi : j< base) : z.mem j=c.mem j := by
    change Function.update b.mem 12 (b.mem 19) j=_
    rw [Function.update_of_ne (show j≠12 by omega)]
    exact (saveB j (by omega) hi).trans (keepA j hj)
  have qt : (z.mem 12).toNat=q := by
    change (Function.update b.mem 12 (b.mem 19) 12).toNat=q
    rw [Function.update_self,saveB 19 (by decide) (by omega),oldQ,regs.shift]
  have abi : JobLoopRegs z d q base origin frames p :=
    ⟨qt,(congrArg BitVec.toNat (kept 17 (by decide) (by omega))).trans regs.depth,
     (congrArg BitVec.toNat (kept 21 (by decide) (by omega))).trans regs.word,
     (congrArg BitVec.toNat (kept 22 (by decide) (by omega))).trans regs.area,
     (congrArg BitVec.toNat (kept 23 (by decide) (by omega))).trans regs.stride,
     (congrArg BitVec.toNat (kept 30 (by decide) (by omega))).trans regs.originAt,
     (congrArg BitVec.toNat (kept 31 (by decide) (by omega))).trans regs.framesAt,
     (congrArg BitVec.toNat (kept 32 (by decide) (by omega))).trans regs.modulus⟩
  have masked (j : ℕ) : readBit z.mem base j=if origin≤ j ∧ j< origin+(4*q+2) then
      (1+4*x).testBit (j-origin) else readBit c.mem base j := by
    have high:=safe.trans (Nat.le_add_right base (j/w))
    have rz : readBit z.mem base j=readBit b.mem base j := by
      unfold readBit; change (Function.update b.mem 12 (b.mem 19) _).getLsbD _=_
      rw [Function.update_of_ne (by omega)]
    rw [rz,bits]
    split
    · change (a.mem 15).toNat.testBit _=_
      rw [v]
    · unfold readBit; rw [keepA _ (Or.inl (by omega))]
  have low : Finset.range 38⊆jobKernelCells w base origin d q := Finset.subset_union_left
  have usedA : a.written⊆c.written∪jobKernelCells w base origin d q := by
    change (run P ω c jobStartOps.length).written⊆_
    rw [writesA]
    exact Finset.union_subset_union_right ((by decide : regCells jobStartOps⊆Finset.range 38).trans low)
  have storeOk : putFieldCells base origin w⊆jobKernelCells w base origin d q := by
    have row:=job_dispatch_cells (w:=w) (base:=base) (origin:=origin) (q:=q) (i:=0) (Nat.zero_le d)
    simp only [Nat.zero_mul,Nat.add_zero] at row
    exact (Finset.subset_insert ..).trans (Finset.subset_union_right.trans row)
  have usedB := (writesB 26 le_rfl).trans (Finset.union_subset usedA (storeOk.trans Finset.subset_union_right))
  have charge : z.written⊆c.written∪jobKernelCells w base origin d q :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (low (by decide)),usedB⟩
  dsimp only
  rw [finish]
  exact ⟨rfl,abi,single_job_image old masked,masked,kept 36 (by decide) (by omega),kept 37 (by decide) (by omega),
    inB.trans inA,outB.trans outA,coinsB.trans coinsA,fun t ht=>(run_written_mono P ω c ht).trans (by rw [finish]; exact charge)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobHeap -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem ProjectionBankFrame.trans {w d q base jobs frames : ℕ} {a b c : Config w}
    (ab : ProjectionBankFrame d q base jobs frames a b) (bc : ProjectionBankFrame d q base jobs frames b c) :
    ProjectionBankFrame d q base jobs frames a c := fun j h k=>(bc j h k).trans (ab j h k)

theorem away_from_projection_slot {stride pos i count j : ℕ} (inside : i < count)
    (away : j < pos ∨ pos+count*stride ≤ j) :
    j < pos+i*stride ∨ pos+i*stride+stride ≤ j := by
  have fits := Nat.mul_le_mul_right stride inside
  rw [Nat.succ_mul] at fits
  omega

theorem frame_bank_after_job {w d q base origin frames i : ℕ} {a b : Config w} {fs : List ProjectionFrame}
    (old : FrameBankAt a base frames q fs) (len : fs.length=d)
    (apart : ProjectionBanksApart d q frames origin) (live : i≤ d)
    (mask : ∀ j,j< origin+i*(4*q+2) ∨ origin+i*(4*q+2)+(4*q+2)≤ j → readBit b.mem base j=readBit a.mem base j) :
    FrameBankAt b base frames q fs := by
  intro r f found j bit
  apply Eq.trans _ (old r f found j bit)
  apply mask
  have low : r< d := (List.getElem?_eq_some_iff.mp found).1.trans_le len.le
  let stride:=4*q+2
  have inside : r*stride+stride≤ d*stride := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right stride low
  have other := projection_job_interval_fits q d i live
  change i*stride+stride≤(d+1)*stride at other
  change j< stride at bit
  change frames+d*stride≤ origin ∨ origin+(d+1)*stride≤ frames at apart
  change frames+r*stride+j< origin+i*stride ∨ origin+i*stride+stride≤ frames+r*stride+j
  rcases apart with h|h <;> omega

theorem job_bank_after_frame {w d q base origin frames i : ℕ} {a b : Config w} {pending : List (ℕ×ℕ)}
    (old : HeaderImage a base origin (packedJobBankImage d q pending))
    (apart : ProjectionBanksApart d q frames origin) (inner : i< d)
    (mask : ∀ j,j< frames+i*(4*q+2) ∨ frames+i*(4*q+2)+(4*q+2)≤ j → readBit b.mem base j=readBit a.mem base j) :
    HeaderImage b base origin (packedJobBankImage d q pending) := by
  intro j hj
  apply Eq.trans _ (old j hj)
  apply mask
  rw [job_bank_image_size] at hj
  let stride:=4*q+2
  have bound : i*stride+stride≤ d*stride := by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ inner
  change j<(d+1)*stride at hj
  change frames+d*stride≤ origin ∨ origin+(d+1)*stride≤ frames at apart
  change origin+j< frames+i*stride ∨ frames+i*stride+stride≤ origin+j
  rcases apart with h|h <;> omega

theorem terminal_job_heap_cycle_bits {P : Program} {w d q base jobs frames p entry frame empty x : ℕ}
    (site : JobKernelHeadAt P entry frame empty) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (fs : List ProjectionFrame) (out : ℕ×ℕ) (more : List (ℕ×ℕ))
    (old : ProjectionJobHeap c d q base jobs frames p ⟨(fs,out),(d,x)::more⟩)
    (apart : ProjectionBanksApart d q frames jobs) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (pFit : p≤2^q) (countFit : 2*(d+1)<2^w) (endFit : jobs+d*(4*q+2)<2^w)
    (cap : base+(jobs+d*(4*q+2))/w+1<2^w) :
    ∃ t,let z:=run P ω c t
      z.pc=entry ∧ ProjectionJobHeap z d q base jobs frames p
        (projectionJobStep d (projectionFrameLane p) ⟨(fs,out),(d,x)::more⟩) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ProjectionBankFrame d q base jobs frames c z ∧
      ∀ s≤ t,(run P ω c s).written⊆c.written∪jobKernelCells w base jobs d q := by
  have len : fs.length=d := old.length
  have tail : fs.drop d=[] := List.drop_eq_nil_of_le len.le
  have stepEq : projectionJobStep d (projectionFrameLane p) ⟨(fs,out),(d,x)::more⟩=⟨(fs,(out.2,x)),more⟩ := by
    simp [projectionJobStep,projectionFrameLane,tail]
  obtain ⟨n,loc,abi,one,two,bank,bits,ins,outs,coins,used⟩ := terminal_job_cycle site ω c pc old.regs more
    old.invariant.1 old.invariant.2.1 (fun z hz=>(old.invariant.2.2 z hz).trans_le pFit) old.jobBank hw wide safe countFit endFit cap
  have framesAt := frame_bank_after_job old.frameBank len apart (le_rfl (a:=d)) (b:=run P ω c n) (by
    intro j hj; rw [bits,if_neg (by omega)])
  have inv:=projection_job_step_invariant d p (projectionFrameLane p) (projection_frame_lane_values p) _ old.invariant
  rw [stepEq] at inv ⊢
  refine ⟨n,loc,⟨abi,framesAt,bank,(congrArg BitVec.toNat one).trans old.second,two,len,old.fits,inv⟩,ins,outs,coins,?_,used⟩
  intro j hj _
  have slot:=away_from_projection_slot (i:=d) (Nat.lt_succ_self d) hj
  rw [bits,if_neg (by omega)]

theorem start_projection_job_heap_bits {P : Program} {w d q base jobs frames p entry scan x : ℕ}
    (site : JobStartAt P entry scan) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (st : ProjectionWords) (old : ProjectionJobHeap c d q base jobs frames p ⟨st,[]⟩)
    (apart : ProjectionBanksApart d q frames jobs) (input : (c.mem 16).toNat=x)
    (fit : x< p) (pFit : p≤2^q) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (cap : base+jobs/w+1<2^w) :
    let z:=run P ω c 37
    z.pc=scan ∧ ProjectionJobHeap z d q base jobs frames p ⟨st,[(0,x)]⟩ ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ProjectionBankFrame d q base jobs frames c z ∧
      ∀ s≤37,(run P ω c s).written⊆c.written∪jobKernelCells w base jobs d q := by
  obtain ⟨loc,abi,bank,bits,one,two,ins,outs,coins,used⟩ := start_projection_job site ω c pc old.regs input
    (fit.trans_le pFit) hw wide safe cap old.jobBank
  have frameBank := frame_bank_after_job old.frameBank old.length apart (Nat.zero_le d) (b:=run P ω c 37) (by
    intro j hj; simp only [Nat.zero_mul,Nat.add_zero] at hj; rw [bits,if_neg (by omega)])
  have inv : JobInvariant d p ⟨st,[(0,x)]⟩ := by
    refine ⟨⟨Nat.zero_le _,trivial⟩,?_,?_⟩
    · intro k
      by_cases h : k=0 <;> simp [jobsAt,h]
    · intro z hz
      simpa only [List.mem_singleton.mp hz] using fit
  refine ⟨loc,⟨abi,frameBank,bank,(congrArg BitVec.toNat one).trans old.first,(congrArg BitVec.toNat two).trans old.second,
    old.length,old.fits,inv⟩,ins,outs,coins,?_,used⟩
  intro j hj _
  have slot:=away_from_projection_slot (i:=0) (Nat.succ_pos d) hj
  simp only [Nat.zero_mul,Nat.add_zero] at slot
  rw [bits,if_neg (by omega)]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLanePush -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionLanePush_finished_dispatch (p : Nat) (s : ProjectionDispatch) (ready : s.jobs=[]) (t : Nat) :
    (dispatch p)^[t] s=s := by
  have fixed : dispatch p s=s := by simp [dispatch,ready]
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply,fixed,ih]

private theorem lemma92ProjectionLanePush_finish_unique (p : Nat) (s : ProjectionDispatch) (t u : Nat)
    (atT : ((dispatch p)^[t] s).jobs=[]) (atU : ((dispatch p)^[u] s).jobs=[]) :
    (dispatch p)^[t] s=(dispatch p)^[u] s := by
  calc
    _ = (dispatch p)^[u] ((dispatch p)^[t] s) := (lemma92ProjectionLanePush_finished_dispatch p _ atT u).symm
    _ = (dispatch p)^[t] ((dispatch p)^[u] s) := by
      rw [← Function.iterate_add_apply,Nat.add_comm u t,Function.iterate_add_apply]
    _ = _ := lemma92ProjectionLanePush_finished_dispatch p _ atU t

theorem projection_slot_push (p : Nat) (st : ProjectionWords) (x : Nat) (pos : 0 < p) :
    let d := st.1.length
    let initial : ProjectionJobs ProjectionWords := ⟨st,[(0,x)]⟩
    let result := projectionSlotRun d (projectionFrameLane p) (jobTicket d 0) (jobSlotsOf initial)
    result.state=pushWords p d st x ∧ ∀ i,result.slots i=[] := by
  intro d initial result
  let lane := projectionFrameLane p
  let fuel := jobTicket d 0
  let final := projectionJobRun d lane fuel initial
  let cap := max p (x+1)
  have safe : LaneValues cap lane := projection_frame_lane_values_le pos (Nat.le_max_left ..)
  have fit : x < cap := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)
  have inv : JobInvariant d cap initial := by
    refine ⟨⟨Nat.zero_le _,True.intro⟩,?_,?_⟩
    · intro i
      by_cases h : i=0 <;> simp [initial,jobsAt,h]
    · intro z hz
      have eq : z=(0,x) := List.mem_singleton.mp hz
      simpa only [eq] using fit
  have bridge := (projection_driver_invariant d cap lane safe fuel initial inv).2
  have limit : projectionJobRank d initial.pending ≤ fuel := Nat.le_refl _
  have done : final.pending=[] := projection_driver_terminates d cap lane safe fuel initial inv limit
  let start := frameDispatchOf initial
  have sim : frameDispatchOf final=(dispatch p)^[fuel] start :=
    projection_frame_job_run p d fuel initial rfl
  let pushed := pushWords p d st x
  obtain ⟨t,drained,_⟩ := dispatch_one p d st.1 [] st.2 x [] rfl
  have target : (dispatch p)^[t] start=⟨pushed.1,pushed.2,[]⟩ := by
    simpa only [start,frameDispatchOf,initial,pushed,Prod.mk.eta,List.nil_append,List.length_nil] using drained
  have atFuel : ((dispatch p)^[fuel] start).jobs=[] := by rw [←sim]; exact done
  have atTime : ((dispatch p)^[t] start).jobs=[] := by rw [target]
  have eq := sim.trans ((lemma92ProjectionLanePush_finish_unique p start fuel t atFuel atTime).trans target)
  have state : final.state=pushed := Prod.ext (congrArg ProjectionDispatch.frames eq) (congrArg ProjectionDispatch.out eq)
  refine ⟨?_,projection_driver_single_ready d cap lane safe st x fit⟩
  change (projectionSlotRun d lane fuel (jobSlotsOf initial)).state=pushed
  rw [bridge]
  exact state

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDrain -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionJobDrain_projection_idle_run {S : Type} (d : ℕ) (lane : ProjectionLane S) (st : S) (t : ℕ) :
    projectionJobRun d lane t ⟨st,[]⟩=⟨st,[]⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private theorem lemma92ProjectionJobDrain_empty_job_heap_bits {P : Program} {w d q base jobs frames p entry frame empty : ℕ}
    (site : JobKernelHeadAt P entry frame empty) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (st : ProjectionWords) (old : ProjectionJobHeap c d q base jobs frames p ⟨st,[]⟩)
    (hw : 3≤ w) (safe : 38≤ base) (countFit : 2*(d+1)<2^w)
    (endFit : jobs+d*(4*q+2)<2^w) (cap : base+(jobs+d*(4*q+2))/w+1<2^w) :
    ∃ t,let z:=run P ω c t
      z.pc=empty ∧ ProjectionJobHeap z d q base jobs frames p ⟨st,[]⟩ ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧ z.written⊆c.written∪jobKernelCells w base jobs d q := by
  let r:=old.regs
  obtain ⟨t,loc,org,modu,ins,outs,coins,keep,used⟩ := dispatch_projection_empty site.dispatch ω c pc old.jobBank
    r.depth r.originAt r.word r.area r.stride hw (by omega) countFit endFit cap
  let z:=run P ω c t
  have sm : jobSearchCells⊆Finset.range 38 := by decide
  have bit (j : ℕ) : readBit z.mem base j=readBit c.mem base j := by
    unfold readBit
    rw [keep]
    exact fun m=> Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _)) (Finset.mem_range.mp (sm m))
  have num (j : ℕ) (hj : j∉jobSearchCells) := congrArg BitVec.toNat (keep j hj)
  have next : JobLoopRegs z d q base jobs frames p :=
    ⟨(num 12 (by decide)).trans r.shift,(num 17 (by decide)).trans r.depth,(num 21 (by decide)).trans r.word,
     (num 22 (by decide)).trans r.area,(num 23 (by decide)).trans r.stride,
     (congrArg BitVec.toNat org).trans r.originAt,(num 31 (by decide)).trans r.framesAt,(congrArg BitVec.toNat modu).trans r.modulus⟩
  exact ⟨t,loc,⟨next,fun i f found j hj=>(bit _).trans (old.frameBank i f found j hj),
    fun j hj=>(bit _).trans (old.jobBank j hj),(num 36 (by decide)).trans old.first,(num 37 (by decide)).trans old.second,
    old.length,old.fits,old.invariant⟩,ins,outs,coins,(fun j _ _=> bit j),(used t le_rfl).trans (Finset.union_subset_union_right
      (sm.trans Finset.subset_union_left))⟩

private theorem lemma92ProjectionJobDrain_run_projection_job_loop_with_frame {P : Program} {w d q base jobs frames p entry frame empty : ℕ}
    (site : JobKernelHeadAt P entry frame empty) (ω : ℕ→BitVec w) (arena : Finset ℕ)
    (R : Config w → Config w → Prop) (compose : ∀ {a b z}, R a b → R b z → R a z)
    (ofFrame : ∀ {c z}, ProjectionBankFrame d q base jobs frames c z → R c z)
    (interior : ∀ (c : Config w) (fs : List ProjectionFrame) (out : ℕ×ℕ) (i x : ℕ) (more : List (ℕ×ℕ)),
      c.pc=entry → i < d → ProjectionJobHeap c d q base jobs frames p ⟨(fs,out),(i,x)::more⟩ →
      ∃ t,let z:=run P ω c t
        z.pc=entry ∧ ProjectionJobHeap z d q base jobs frames p (projectionJobStep d (projectionFrameLane p) ⟨(fs,out),(i,x)::more⟩) ∧
        z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ R c z ∧ z.written⊆c.written∪arena)
    (reserved : jobKernelCells w base jobs d q⊆arena)
    (apart : ProjectionBanksApart d q frames jobs) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (pFit : p≤2^q) (countFit : 2*(d+1)<2^w) (endFit : jobs+d*(4*q+2)<2^w)
    (cap : base+(jobs+d*(4*q+2))/w+1<2^w)
    (fuel : ℕ) (c : Config w) (pc : c.pc=entry) (s : ProjectionJobs ProjectionWords)
    (old : ProjectionJobHeap c d q base jobs frames p s) (enough : projectionJobRank d s.pending≤ fuel) :
    ∃ t,let z:=run P ω c t
      z.pc=empty ∧ ProjectionJobHeap z d q base jobs frames p (projectionJobRun d (projectionFrameLane p) fuel s) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ R c z ∧
      ∀ u≤ t,(run P ω c u).written⊆c.written∪arena := by
  have idle (n : ℕ) (a : Config w) (loc : a.pc=entry) (st : ProjectionWords)
      (im : ProjectionJobHeap a d q base jobs frames p ⟨st,[]⟩) :
      ∃ t,let z:=run P ω a t
        z.pc=empty ∧ ProjectionJobHeap z d q base jobs frames p (projectionJobRun d (projectionFrameLane p) n ⟨st,[]⟩) ∧
        z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧ R a z ∧
        ∀ u≤ t,(run P ω a u).written⊆a.written∪arena := by
    obtain ⟨t,done,img,ins,outs,coins,masked,used⟩:=lemma92ProjectionJobDrain_empty_job_heap_bits site ω a loc st im hw safe countFit endFit cap
    rw [lemma92ProjectionJobDrain_projection_idle_run]
    exact ⟨t,done,img,ins,outs,coins,ofFrame masked,fun u hu=>(run_written_mono P ω a hu).trans (used.trans (Finset.union_subset_union_right reserved))⟩
  induction fuel generalizing c s with
  | zero =>
    have quiet := projection_driver_terminates d p (projectionFrameLane p) (projection_frame_lane_values p)
      0 s old.invariant enough
    rcases s with ⟨st,xs⟩
    change xs=[] at quiet
    subst xs
    exact idle 0 c pc st old
  | succ n ih =>
    rcases s with ⟨⟨fs,out⟩,_|⟨⟨i,x⟩,more⟩⟩
    · exact idle (n+1) c pc (fs,out) old
    let initial : ProjectionJobs ProjectionWords:=⟨(fs,out),(i,x)::more⟩
    let next:=projectionJobStep d (projectionFrameLane p) initial
    have stepper : ∃ t,let z:=run P ω c t
        z.pc=entry ∧ ProjectionJobHeap z d q base jobs frames p next ∧ z.input=c.input ∧ z.output=c.output ∧
        z.coinPos=c.coinPos ∧ R c z ∧ z.written⊆c.written∪arena := by
      by_cases inner : i< d
      · exact interior c fs out i x more pc inner old
      have ord : i≤ d := old.invariant.1.1
      obtain rfl : i=d := Nat.le_antisymm ord (Nat.le_of_not_gt inner)
      obtain ⟨t,loc,img,ins,outs,coins,masked,writes⟩ := terminal_job_heap_cycle_bits site ω c pc fs out more old
        apart hw wide safe pFit countFit endFit cap
      exact ⟨t,loc,img,ins,outs,coins,ofFrame masked,(writes t le_rfl).trans (Finset.union_subset_union_right reserved)⟩
    obtain ⟨t,loc,img,ins,outs,coins,stepFrame,writes⟩:=stepper
    have down := projection_job_rank_decreases d (projectionFrameLane p) initial old.invariant.1 (List.cons_ne_nil _ _)
    change projectionJobRank d next.pending< projectionJobRank d initial.pending at down
    change projectionJobRank d initial.pending≤ n+1 at enough
    obtain ⟨v,done,new,ins',outs',coins',restFrame,used⟩ := ih (run P ω c t) loc next img (by omega)
    have charge := (used v le_rfl).trans (Finset.union_subset writes Finset.subset_union_right)
    refine ⟨t+v,?_⟩
    dsimp only
    rw [run_add]
    exact ⟨done,new,ins'.trans ins,outs'.trans outs,coins'.trans coins,compose stepFrame restFrame,
      fun u hu=>(run_written_mono P ω c hu).trans (by rw [run_add]; exact charge)⟩

theorem run_projection_job_loop_bits {P : Program} {w d q base jobs frames p entry frame empty : ℕ}
    (site : JobKernelHeadAt P entry frame empty) (ω : ℕ→BitVec w) (arena : Finset ℕ)
    (interior : ProjectionInteriorBitsCycle P ω d q base jobs frames p entry arena)
    (reserved : jobKernelCells w base jobs d q⊆arena)
    (apart : ProjectionBanksApart d q frames jobs) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (pFit : p≤2^q) (countFit : 2*(d+1)<2^w) (endFit : jobs+d*(4*q+2)<2^w)
    (cap : base+(jobs+d*(4*q+2))/w+1<2^w)
    (fuel : ℕ) (c : Config w) (pc : c.pc=entry) (s : ProjectionJobs ProjectionWords)
    (old : ProjectionJobHeap c d q base jobs frames p s) (enough : projectionJobRank d s.pending≤ fuel) :
    ∃ t,let z:=run P ω c t
      z.pc=empty ∧ ProjectionJobHeap z d q base jobs frames p (projectionJobRun d (projectionFrameLane p) fuel s) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧
      ∀ u≤ t,(run P ω c u).written⊆c.written∪arena := by
  exact lemma92ProjectionJobDrain_run_projection_job_loop_with_frame site ω arena (ProjectionBankFrame d q base jobs frames)
    (fun h k=> h.trans k) (fun h=> h) interior reserved apart hw wide safe pFit countFit endFit cap fuel c pc s old enough

private theorem lemma92ProjectionJobDrain_physical_projection_push_with_frame {P : Program} {w d q base jobs frames p entry frame empty start x : ℕ}
    (init : JobStartAt P start entry) (site : JobKernelHeadAt P entry frame empty)
    (ω : ℕ→BitVec w) (arena : Finset ℕ) (R : Config w → Config w → Prop) (compose : ∀ {a b z}, R a b → R b z → R a z)
    (ofFrame : ∀ {c z}, ProjectionBankFrame d q base jobs frames c z → R c z)
    (interior : ∀ (c : Config w) (fs : List ProjectionFrame) (out : ℕ×ℕ) (i x : ℕ) (more : List (ℕ×ℕ)),
      c.pc=entry → i < d → ProjectionJobHeap c d q base jobs frames p ⟨(fs,out),(i,x)::more⟩ →
      ∃ t,let z:=run P ω c t
        z.pc=entry ∧ ProjectionJobHeap z d q base jobs frames p (projectionJobStep d (projectionFrameLane p) ⟨(fs,out),(i,x)::more⟩) ∧
        z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ R c z ∧ z.written⊆c.written∪arena)
    (reserved : jobKernelCells w base jobs d q⊆arena)
    (apart : ProjectionBanksApart d q frames jobs) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (pFit : p≤2^q) (countFit : 2*(d+1)<2^w) (endFit : jobs+d*(4*q+2)<2^w)
    (cap : base+(jobs+d*(4*q+2))/w+1<2^w)
    (c : Config w) (pc : c.pc=start) (st : ProjectionWords)
    (old : ProjectionJobHeap c d q base jobs frames p ⟨st,[]⟩) (input : (c.mem 16).toNat=x) (fit : x< p) :
    ∃ t,let z:=run P ω c t
      z.pc=empty ∧ ProjectionJobHeap z d q base jobs frames p ⟨pushWords p d st x,[]⟩ ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ R c z ∧
      ∀ u≤ t,(run P ω c u).written⊆c.written∪arena := by
  let a:=run P ω c 37
  have headCap : base+jobs/w+1<2^w :=
    (Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right (Nat.le_add_right jobs (d*(4*q+2)))) base)).trans_lt cap
  obtain ⟨loc,image,ins,outs,coins,startFrame,writes⟩:=start_projection_job_heap_bits init ω c pc st old apart input fit pFit hw wide safe headCap
  let initial : ProjectionJobs ProjectionWords:=⟨st,[(0,x)]⟩
  let fuel:=jobTicket d 0
  have enough : projectionJobRank d initial.pending≤ fuel := Nat.le_refl _
  let final:=projectionJobRun d (projectionFrameLane p) fuel initial
  have quiet : final.pending=[] := projection_driver_terminates d p (projectionFrameLane p) (projection_frame_lane_values p)
    fuel initial image.invariant enough
  have chosen:=projection_slot_push p st x (Nat.zero_lt_of_lt fit)
  have len : st.1.length=d := old.length
  rw [len] at chosen
  have same := (projection_driver_invariant d p (projectionFrameLane p) (projection_frame_lane_values p) fuel initial image.invariant).2
  have equality : final.state=pushWords p d st x := by
    exact ((congrArg ProjectionJobSlots.state same).symm).trans chosen.1
  have endState : final=⟨pushWords p d st x,[]⟩ := by
    cases e : final with
    | mk a b => rw [e] at equality quiet; cases equality; cases quiet; rfl
  obtain ⟨t,done,next,ins',outs',coins',restFrame,used⟩ := lemma92ProjectionJobDrain_run_projection_job_loop_with_frame site ω arena R compose ofFrame interior reserved apart hw wide
    safe pFit countFit endFit cap fuel a loc initial image enough
  change ProjectionJobHeap _ _ _ _ _ _ _ final at next
  rw [endState] at next
  have earlier := (writes 37 le_rfl).trans (Finset.union_subset_union_right reserved)
  have charge := (used t le_rfl).trans (Finset.union_subset earlier Finset.subset_union_right)
  refine ⟨37+t,?_⟩
  dsimp only
  rw [run_add]
  exact ⟨done,next,ins'.trans ins,outs'.trans outs,coins'.trans coins,compose (ofFrame startFrame) restFrame,
    fun u hu=>(run_written_mono P ω c hu).trans (by rw [run_add]; exact charge)⟩

theorem physical_projection_push_of_interior_bits {P : Program} {w d q base jobs frames p entry frame empty start x : ℕ}
    (init : JobStartAt P start entry) (site : JobKernelHeadAt P entry frame empty)
    (ω : ℕ→BitVec w) (arena : Finset ℕ) (interior : ProjectionInteriorBitsCycle P ω d q base jobs frames p entry arena)
    (reserved : jobKernelCells w base jobs d q⊆arena)
    (apart : ProjectionBanksApart d q frames jobs) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (pFit : p≤2^q) (countFit : 2*(d+1)<2^w) (endFit : jobs+d*(4*q+2)<2^w)
    (cap : base+(jobs+d*(4*q+2))/w+1<2^w)
    (c : Config w) (pc : c.pc=start) (st : ProjectionWords)
    (old : ProjectionJobHeap c d q base jobs frames p ⟨st,[]⟩) (input : (c.mem 16).toNat=x) (fit : x< p) :
    ∃ t,let z:=run P ω c t
      z.pc=empty ∧ ProjectionJobHeap z d q base jobs frames p ⟨pushWords p d st x,[]⟩ ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧
      ∀ u≤ t,(run P ω c u).written⊆c.written∪arena := by
  exact lemma92ProjectionJobDrain_physical_projection_push_with_frame init site ω arena (ProjectionBankFrame d q base jobs frames)
    (fun h k=> h.trans k) (fun h=> h) interior reserved apart hw wide safe pFit countFit endFit cap c pc st old input fit

end ExactPatternStream.HashProof
end

/- Stage.ProjectionInteriorCycle -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionInteriorCycle_interior_field_cells {w q base origin d i : ℕ} (h : i ≤ d) :
    putFieldCells base (origin+i*(4*q+2)) w ⊆ jobKernelCells w base origin d q :=
  (Finset.subset_insert ..).trans (Finset.subset_union_right.trans (job_dispatch_cells h))

theorem finish_frame_jobs {P : Program} {w d q base jobs frames p i entry scan : ℕ}
    (site : JobFrameTailAt P entry scan) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (args : FrameReturnRegs c d q base jobs frames p i) (more next : List (ℕ×ℕ))
    (old : HeaderImage c base jobs (packedJobBankImage d q more)) (inner : i < d) (ord : orderedJobs i more)
    (hw : 3 ≤ w) (width : 4*q+2 ≤ w) (safe : 38 ≤ base) (tag : (c.mem 17).toNat ≤ 2)
    (send : (c.mem 17).toNat=0 → ∃ a b, (c.mem 28).toNat=a ∧ (c.mem 29).toNat=b ∧
      next=(i+1,a)::(i+1,b)::more ∧ a < 2^q ∧ b < 2^q)
    (idle : (c.mem 17).toNat ≠ 0 → next=more)
    (cursor : jobs+(i+1)*(4*q+2) < 2^w) (cap : base+(jobs+(i+1)*(4*q+2))/w+1 < 2^w) :
    let off := jobs+(i+1)*(4*q+2)
    ∃ n, let e:=run P ω c n
      e.pc=scan ∧ JobLoopRegs e d q base jobs frames p ∧ HeaderImage e base jobs (packedJobBankImage d q next) ∧
      (∀ j,j < off ∨ off+(4*q+2) ≤ j → readBit e.mem base j=readBit c.mem base j) ∧
      e.mem 36=c.mem 36 ∧ e.mem 37=c.mem 37 ∧ e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      e.written ⊆ c.written∪jobKernelCells w base jobs d q := by
  intro off
  let takeStore := (c.mem 17).toNat=0
  let ticks := if takeStore then 3 else 4
  let a:=run P ω c ticks
  obtain ⟨pcA,insA,outsA,coinsA,keepA,writesA⟩:=select_frame_children site ω c pc hw tag
  change a.pc=(if (c.mem 17).toNat=0 then entry+4 else entry+43) at pcA
  have regsA : FrameReturnRegs a d q base jobs frames p i := args.transport (fun j lo hi=> keepA j (by omega))
  have bitsA (j : ℕ) : readBit a.mem base j=readBit c.mem base j := by
    unfold readBit; rw [keepA]; have high:=safe.trans (Nat.le_add_right base (j/w)); omega
  have bankA : HeaderImage a base jobs (packedJobBankImage d q more) := fun j h=>(bitsA _).trans (old j h)
  let arena:=jobKernelCells w base jobs d q
  have low : Finset.range 38 ⊆ arena := Finset.subset_union_left
  have wrA : a.written ⊆ c.written∪arena :=
    writesA.le.trans (Finset.union_subset_union_right ((by decide : ({35}:Finset ℕ) ⊆ Finset.range 38).trans low))
  have stage : ∃ v,let b:=run P ω a v
      b.pc=entry+43 ∧ FrameReturnRegs b d q base jobs frames p i ∧
      HeaderImage b base jobs (packedJobBankImage d q next) ∧
      (∀ j,j < off ∨ off+(4*q+2) ≤ j → readBit b.mem base j=readBit c.mem base j) ∧
      b.mem 36=c.mem 36 ∧ b.mem 37=c.mem 37 ∧ b.input=c.input ∧ b.output=c.output ∧ b.coinPos=c.coinPos ∧
      b.written ⊆ c.written∪arena := by
    by_cases z : (c.mem 17).toNat=0
    · obtain ⟨y,v,first,second,eqn,fy,fv⟩:=send z
      have atStore : a.pc=entry+4 := by simpa only [if_pos z] using pcA
      obtain ⟨loc,bank,inp,out,coins,bits,keep,writes⟩:=store_projection_children ω a atStore site.args site.store
        more ord inner bankA regsA.word regsA.area regsA.stride ((congrArg BitVec.toNat (keepA 28 (by decide))).trans first)
        ((congrArg BitVec.toNat (keepA 29 (by decide))).trans second) regsA.jobsAt regsA.level hw width fy fv safe cursor cap
      exact ⟨39,loc,regsA.transport (fun j lo hi=> keep j (by omega) (by omega)),eqn ▸ bank,
        fun j hj=> by rw [bits,if_neg (by change ¬(off ≤ j ∧ j < off+(4*q+2)); omega)]; exact bitsA j,
        (keep 36 (by decide) (by omega)).trans (keepA 36 (by decide)),(keep 37 (by decide) (by omega)).trans (keepA 37 (by decide)),
        inp.trans insA,out.trans outsA,coins.trans coinsA,
        (writes 39 le_rfl).trans (Finset.union_subset wrA ((lemma92ProjectionInteriorCycle_interior_field_cells inner).trans Finset.subset_union_right))⟩
    · exact ⟨0,by change a.pc=entry+43; simpa only [if_neg z] using pcA,regsA,idle z ▸ bankA,fun j _=> bitsA j,
        keepA 36 (by decide),keepA 37 (by decide),insA,outsA,coinsA,wrA⟩
  obtain ⟨v,loc,abi,bank,mask,first,second,ins,outs,coins,budget⟩:=stage
  let b:=run P ω a v
  obtain ⟨atScan,regs,unchanged,r36,r37,inp,out,coin,allocated⟩:=resume_frame_scan site ω b loc abi hw safe
  refine ⟨ticks+(v+8),?_⟩
  dsimp only
  rw [run_add,run_add]
  exact ⟨atScan,regs,fun j hj=>(unchanged _).trans (bank j hj),fun j hj=>(unchanged _).trans (mask j hj),
    r36.trans first,r37.trans second,inp.trans ins,out.trans outs,coin.trans coins,
    allocated.trans (Finset.union_subset budget (low.trans Finset.subset_union_right))⟩

theorem interior_job_heap_bits {P : Program} {w d q base jobs frames p entry frame empty : ℕ}
    (head : JobKernelHeadAt P entry frame empty) (kernel : FrameCallAt P frame)
    (tail : JobFrameTailAt P (frame+116) entry) (ω : ℕ → BitVec w)
    (apart : ProjectionBanksApart d q frames jobs) (hw : 3 ≤ w) (wide : 4*q+2 ≤ w) (safe : 38 ≤ base)
    (pFit : p ≤ 2^q) (mulFit : p*p ≤ 2^w) (countFit : 2*(d+1) < 2^w)
    (endJobs : jobs+d*(4*q+2) < 2^w) (jobCap : base+(jobs+d*(4*q+2))/w+1 < 2^w)
    (endFrames : frames+d*(4*q+2) < 2^w) (frameCap : base+(frames+d*(4*q+2))/w+1 < 2^w) :
    ProjectionInteriorBitsCycle P ω d q base jobs frames p entry
      (jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q) := by
  intro c fs out i x more pc inner old
  let s:=projectionJobStep d (projectionFrameLane p) ⟨(fs,out),(i,x)::more⟩
  let arena:=jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q
  obtain ⟨n,locA,regA,jobsA,maskA,oneA,twoA,inA,outA,coinA,writeA⟩ :=
    route_pending_frame head ω c pc old.regs more inner old.invariant.1 old.invariant.2.1
      (fun z hz=>(old.invariant.2.2 z hz).trans_le pFit) old.jobBank hw wide safe countFit endJobs jobCap
  let a:=run P ω c n
  have len : fs.length=d := old.length
  have framesA : FrameBankAt a base frames q fs := frame_bank_after_job old.frameBank len apart inner.le (by
    intro j hj; rw [maskA,if_neg (by omega)])
  let f:=fs[i]'(inner.trans_le len.ge)
  have found : fs[i]?=some f := List.getElem?_eq_getElem (inner.trans_le len.ge)
  have good : f.Fits p := old.fits _ (List.mem_of_getElem? found)
  have input : x < p := old.invariant.2.2 _ List.mem_cons_self
  let room (start n : ℕ) (cmp : n ≤ d) : start+n*(4*q+2) ≤ start+d*(4*q+2) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ cmp) _
  obtain ⟨t,_,locB,frameB,carried,tag,inB,outB,coinB,maskB,_,wB,baseB,strideB,saved,keepB,writeB,_⟩ :=
    call_popped_frame kernel hw wide pFit mulFit fs out f found good x input ω a locA framesA regA.address regA.word
      regA.area regA.stride regA.value regA.originAt regA.framesAt regA.modulus (by omega)
      ((room frames i inner.le).trans_lt endFrames)
      ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (room frames i inner.le)) base) 1).trans_lt frameCap)
  let b:=run P ω a t
  have jobsB : HeaderImage b base jobs (packedJobBankImage d q more) :=
    job_bank_after_frame jobsA apart inner (by intro j hj; apply maskB; omega)
  obtain ⟨shape,lane,newLen,newFits,emit,idle⟩ := interior_job_values p d i x fs out more f found inner old.fits input
  have num (r : ℕ) (h : 30 ≤ r) (ne : r ≠ 33) (hi : r < base) :=
    congrArg BitVec.toNat (keepB r h ne hi)
  have regsB : FrameReturnRegs b d q base jobs frames p i :=
    ⟨wB,baseB,strideB,(num 30 (by decide) (by decide) (by omega)).trans regA.originAt,
      (num 31 (by decide) (by decide) (by omega)).trans regA.framesAt,
      (num 32 (by decide) (by decide) (by omega)).trans regA.modulus,
      (congrArg BitVec.toNat saved).trans regA.depth,(num 34 (by decide) (by decide) (by omega)).trans regA.level⟩
  obtain ⟨v,done,regE,bankE,maskE,r36,r37,inE,outE,coinE,writeE⟩ :=
    finish_frame_jobs tail ω b locB regsB more s.pending jobsB inner old.invariant.1.2 hw wide safe
      (tag.le.trans (action_fits good input).1.count_le) (fun z=> by
        obtain ⟨y,v,h,pending,yFit,vFit⟩:=emit (tag.symm.trans z)
        rw [h] at carried
        exact ⟨y,v,carried.1,carried.2,pending,yFit.trans_le pFit,vFit.trans_le pFit⟩)
      (fun h=>(idle (fun z=> h (tag.trans z))).2) ((room jobs (i+1) inner).trans_lt endJobs)
      ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (room jobs (i+1) inner)) base) 1).trans_lt jobCap)
  let e:=run P ω b v
  have bankBefore : FrameBankAt b base frames q s.state.1 := by rw [show s.state=_ from lane]; exact frameB
  have framesE : FrameBankAt e base frames q s.state.1 :=
    frame_bank_after_job bankBefore (newLen.trans len) apart inner maskE
  have pair : s.state.2=out := congrArg Prod.snd shape
  have oldOne : (c.mem 36).toNat=out.1 := old.first
  have oldTwo : (c.mem 37).toNat=out.2 := old.second
  have doneHeap : ProjectionJobHeap e d q base jobs frames p s := by
    refine ⟨regE,framesE,bankE,?_,?_,newLen.trans len,newFits,
      projection_job_step_invariant d p _ (projection_frame_lane_values p) _ old.invariant⟩
    · rw [pair]
      exact (congrArg BitVec.toNat r36).trans ((num 36 (by decide) (by decide) (by omega)).trans ((congrArg BitVec.toNat oneA).trans oldOne))
    · rw [pair]
      exact (congrArg BitVec.toNat r37).trans ((num 37 (by decide) (by decide) (by omega)).trans ((congrArg BitVec.toNat twoA).trans oldTwo))
  have wA : a.written ⊆ c.written∪arena := (writeA n le_rfl).trans (Finset.union_subset_union_right Finset.subset_union_left)
  have included : Finset.range 34∪putFieldCells base (frames+i*(4*q+2)) w ⊆ arena :=
    Finset.union_subset ((Finset.range_mono (by decide : 34 ≤ 38)).trans (Finset.subset_union_left.trans Finset.subset_union_left))
      ((lemma92ProjectionInteriorCycle_interior_field_cells inner.le).trans Finset.subset_union_right)
  have wB := (writeB t le_rfl).trans (Finset.union_subset wA (included.trans Finset.subset_union_right))
  refine ⟨n+(t+v),?_⟩
  dsimp only
  rw [run_add,run_add]
  refine ⟨done,doneHeap,inE.trans (inB.trans inA),outE.trans (outB.trans outA),coinE.trans (coinB.trans coinA),
    ?_,writeE.trans (Finset.union_subset wB (Finset.subset_union_left.trans Finset.subset_union_right))⟩
  intro j awayJobs awayFrames
  have awayPop:=away_from_projection_slot (Nat.lt_succ_of_le inner.le) awayJobs
  have awayChild:=away_from_projection_slot (Nat.succ_lt_succ inner) awayJobs
  have awayFrame:=away_from_projection_slot inner awayFrames
  apply (maskE j awayChild).trans
  apply (maskB j (by omega)).trans
  rw [maskA,if_neg (by omega)]

end ExactPatternStream.HashProof
end

/- Stage.WriteFootprintFrame -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

private theorem lemma92WriteFootprintFrame_step_prior {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (cells : Finset ℕ) (c : Config w) :
    step Q ω (withPriorWrites cells c) = withPriorWrites cells (step Q ω c) := by
  cases f : Q[c.pc]? with
  | none => simp [withPriorWrites,step,f]
  | some i =>
    cases i with
    | bltz i l =>
      by_cases test : (c.mem i).msb=true <;> simp [step,withPriorWrites,f,test]
    | read i =>
      cases h : c.input <;> simp [step,withPriorWrites,f,h,Config.assign,Finset.insert_union]
    | _ => simp [withPriorWrites,step,f,Config.assign,Finset.insert_union]

theorem run_prior {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (cells : Finset ℕ) (c : Config w) (t : ℕ) :
    run Q ω (withPriorWrites cells c) t = withPriorWrites cells (run Q ω c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,run_succ,ih,lemma92WriteFootprintFrame_step_prior]

private theorem lemma92WriteFootprintFrame_step_mem_of_unwritten {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (c : Config w) (i : ℕ) (away : i ∉ (step Q ω c).written) :
    (step Q ω c).mem i = c.mem i := by
  cases f : Q[c.pc]? with
  | none => simp [step,f]
  | some instr =>
    cases instr with
    | bltz k l => by_cases test : (c.mem k).msb=true <;> simp [step,f,test]
    | read k =>
      cases inp : c.input <;> simp [step,f,Config.assign,inp] at away ⊢
      exact Function.update_of_ne away.1 _ _
    | _ =>
      simp [step,f,Config.assign] at away ⊢
      all_goals exact Function.update_of_ne away.1 _ _

theorem run_mem_of_unwritten {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (c : Config w) (t i : ℕ) (away : i ∉ (run Q ω c t).written) :
    (run Q ω c t).mem i = c.mem i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ] at away ⊢
    exact (lemma92WriteFootprintFrame_step_mem_of_unwritten Q ω _ _ away).trans
      (ih (fun h => away (step_written_mono Q ω _ h)))

end ExactPatternStream.PackedRAM
end

/- Stage.ProjectionPushRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_push_space {w base jobs frames d q : ℕ} {c z : Config w} (hw : 0< w)
    (used : z.written⊆c.written∪(jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q)) :
    spaceBits w z≤ spaceBits w c+2*(d*(4*q+2))+82*w := by
  let a:=jobKernelCells w base jobs d q
  let b:=jobKernelCells w base frames d q
  have count : z.written.card≤ c.written.card+(a.card+b.card) :=
    (Finset.card_le_card used).trans ((Finset.card_union_le c.written (a∪b)).trans
      (Nat.add_le_add_left (Finset.card_union_le a b) _))
  have charge:=Nat.mul_le_mul_right w count
  repeat rw [Nat.add_mul] at charge
  have j:=job_kernel_bits (base:=base) (origin:=jobs) (d:=d) (q:=q) hw
  have f:=job_kernel_bits (base:=base) (origin:=frames) (d:=d) (q:=q) hw
  change a.card*w≤ _ at j
  change b.card*w≤ _ at f
  unfold spaceBits
  rw [Nat.mul_comm w z.written.card,Nat.mul_comm w c.written.card]
  omega

theorem run_projection_push_bits {P : Program} {w d q base jobs frames p entry done x : ℕ}
    (site : ProjectionPushAt P entry done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (st : ProjectionWords) (old : ProjectionJobHeap c d q base jobs frames p ⟨st,[]⟩)
    (input : (c.mem 16).toNat=x) (fit : x< p)
    (apart : ProjectionBanksApart d q frames jobs) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (pFit : p≤2^q) (mulFit : p*p≤2^w) (countFit : 2*(d+1)<2^w)
    (endJobs : jobs+d*(4*q+2)<2^w) (jobCap : base+(jobs+d*(4*q+2))/w+1<2^w)
    (endFrames : frames+d*(4*q+2)<2^w) (frameCap : base+(frames+d*(4*q+2))/w+1<2^w) :
    let region:=jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q
    ∃ t,let z:=run P ω c t
      z.pc=done ∧ ProjectionJobHeap z d q base jobs frames p ⟨pushWords p d st x,[]⟩ ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧
      ∀ u≤ t,(run P ω c u).written⊆c.written∪region ∧
        spaceBits w (run P ω c u)≤ spaceBits w c+2*(d*(4*q+2))+82*w := by
  intro region
  have loop:=interior_job_heap_bits site.head site.frame site.tail ω apart hw wide safe pFit mulFit countFit
    endJobs jobCap endFrames frameCap
  obtain ⟨t,loc,heap,ins,outs,coins,mask,used⟩ := physical_projection_push_of_interior_bits site.start site.head ω region
    loop Finset.subset_union_left apart hw wide safe pFit countFit endJobs jobCap c pc st old input fit
  exact ⟨t,loc,heap,ins,outs,coins,mask,fun u hu=>⟨used u hu,projection_push_space (by omega) (used u hu)⟩⟩

theorem run_projection_push_masked {P : Program} {w d q base jobs frames p entry done x : ℕ}
    (site : ProjectionPushAt P entry done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (st : ProjectionWords) (old : ProjectionJobHeap c d q base jobs frames p ⟨st,[]⟩)
    (input : (c.mem 16).toNat=x) (fit : x< p)
    (apart : ProjectionBanksApart d q frames jobs) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (pFit : p≤2^q) (mulFit : p*p≤2^w) (countFit : 2*(d+1)<2^w)
    (endJobs : jobs+d*(4*q+2)<2^w) (jobCap : base+(jobs+d*(4*q+2))/w+1<2^w)
    (endFrames : frames+d*(4*q+2)<2^w) (frameCap : base+(frames+d*(4*q+2))/w+1<2^w) :
    let region:=jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q
    ∃ t,let z:=run P ω c t
      z.pc=done ∧ ProjectionJobHeap z d q base jobs frames p ⟨pushWords p d st x,[]⟩ ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧
      ∀ u≤ t,(run P ω c u).written⊆c.written∪region ∧ (∀ j∉region,(run P ω c u).mem j=c.mem j) ∧
        spaceBits w (run P ω c u)≤ spaceBits w c+2*(d*(4*q+2))+82*w := by
  intro region
  let clean:Config w:={c with written:=∅}
  have restore : withPriorWrites c.written clean=c := by simp [withPriorWrites,clean]
  have replay (u : ℕ) : run P ω c u=withPriorWrites c.written (run P ω clean u) := by
    conv_lhs => rw [←restore]
    exact run_prior P ω _ _ _
  obtain ⟨n,doneAt,heap,ins,outs,coins,mask,used⟩ := run_projection_push_bits site ω clean pc st
    ⟨⟨old.regs.shift,old.regs.depth,old.regs.word,old.regs.area,old.regs.stride,old.regs.originAt,old.regs.framesAt,old.regs.modulus⟩,
     old.frameBank,old.jobBank,old.first,old.second,old.length,old.fits,old.invariant⟩ input fit
    apart hw wide safe pFit mulFit countFit endJobs jobCap endFrames frameCap
  refine ⟨n,?_⟩
  dsimp only
  rw [replay n]
  refine ⟨doneAt,⟨⟨heap.regs.shift,heap.regs.depth,heap.regs.word,heap.regs.area,heap.regs.stride,heap.regs.originAt,heap.regs.framesAt,heap.regs.modulus⟩,
     heap.frameBank,heap.jobBank,heap.first,heap.second,heap.length,heap.fits,heap.invariant⟩,
    ins,outs,coins,mask,?_⟩
  intro u hu
  have siteWrites : (run P ω clean u).written⊆region := by simpa [clean] using (used u hu).1
  have charge : (run P ω c u).written⊆c.written∪region := by
    rw [replay]
    exact Finset.union_subset (siteWrites.trans Finset.subset_union_right) Finset.subset_union_left
  refine ⟨charge,?_,projection_push_space (by omega) charge⟩
  intro j away
  rw [replay]
  exact run_mem_of_unwritten P ω clean u j (fun h=> away (siteWrites h))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserRoute -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem ProjectionJobHeap.of_saved {w d q base jobs frames p : ℕ} {s : ProjectionJobs ProjectionWords}
    {c e : Config w} (old : ProjectionJobHeap c d q base jobs frames p s)
    (regs : ∀ j, j < 38 → j ≠ 16 → e.mem j=c.mem j)
    (heap : ∀ j,readBit e.mem base j=readBit c.mem base j) :
    ProjectionJobHeap e d q base jobs frames p s := by
  have n (j : ℕ) (small : j < 38) (away : j ≠ 16) := congrArg BitVec.toNat (regs j small away)
  have r:=old.regs
  exact ⟨⟨(n 12 (by decide) (by decide)).trans r.shift,(n 17 (by decide) (by decide)).trans r.depth,
    (n 21 (by decide) (by decide)).trans r.word,(n 22 (by decide) (by decide)).trans r.area,
    (n 23 (by decide) (by decide)).trans r.stride,(n 30 (by decide) (by decide)).trans r.originAt,
    (n 31 (by decide) (by decide)).trans r.framesAt,(n 32 (by decide) (by decide)).trans r.modulus⟩,
    fun i f member j hj=>(heap _).trans (old.frameBank i f member j hj),
    fun j hj=>(heap _).trans (old.jobBank j hj),(n 36 (by decide) (by decide)).trans old.first,
    (n 37 (by decide) (by decide)).trans old.second,old.length,old.fits,old.invariant⟩

theorem route_projection_bit {Q : Program} {w base jobs frames d b k v entry done : ℕ}
    (site : ProjectionBitAt Q entry done) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (st : ProjectionWords) (old : ProjectionJobHeap c d (hashQ b) base jobs frames (hashPrime b) ⟨st,[]⟩)
    (a : Bool) (count : (c.mem 50).toNat=k) (value : (c.mem 51).toNat=v) (bit : (c.mem 52).toNat=a.toNat)
    (ordinary : 4 ≤ b) (width : 4*hashQ b+2 ≤ w) (safe : 56 ≤ base)
    (bufferBound : k < hashQ b-1) (small : v < 2^k) :
    let r:=hashQ b-1
    let y:=bitStep v a
    let waiting:=k+1 < r
    let ticks:=if waiting then 7 else 10
    let e:=run Q ω c ticks
    e.pc=(if waiting then done else entry+10) ∧
      (e.mem 50).toNat=(if waiting then k+1 else 0) ∧ (e.mem 51).toNat=(if waiting then y else 0) ∧
      (¬waiting → (e.mem 16).toNat=y) ∧ y < hashPrime b ∧
      ProjectionJobHeap e d (hashQ b) base jobs frames (hashPrime b) ⟨st,[]⟩ ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      (∀ j ∉ projectionBitCells,e.mem j=c.mem j) ∧ e.written ⊆ c.written∪projectionBitCells := by
  intro r y waiting ticks e
  let mid:=run Q ω c 6
  have big : 2 ≤ hashQ b := by unfold hashQ; omega
  have wpos : 0 < w := by omega
  have qv : (c.mem 12).toNat=hashQ b := old.regs.shift
  have smallY : y < 2^(k+1) := by
    cases a <;> simp only [y,bitStep,pow_succ,Bool.false_eq_true,if_false,if_true] <;> omega
  have fitY : y < hashPrime b := smallY.trans_le
    ((Nat.pow_le_pow_right (n:=2) (by decide) bufferBound).trans (prime_interval b ordinary).1)
  have powFit : y < 2^w := smallY.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1 < 2^w from Nat.one_lt_two_pow_iff.mpr wpos.ne')
  have cntFit : k+1 < 2^w := (by omega : k+1 ≤ w).trans_lt Nat.lt_two_pow_self
  have advanced : (c.mem 50+1).toNat=k+1 := by rw [BitVec.toNat_add,count,one,Nat.mod_eq_of_lt cntFit]
  have block : (c.mem 12-1).toNat=r := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,qv,one]; omega),qv,one]
  have val : (c.mem 51+c.mem 51+c.mem 52).toNat=y := by
    have raw : v+v+a.toNat=y := by cases a <;> simp [y,bitStep]; all_goals omega
    rw [BitVec.toNat_add,BitVec.toNat_add,value,bit,Nat.mod_eq_of_lt (show v+v < 2^w by omega),raw,Nat.mod_eq_of_lt powFit]
  have sign : ((c.mem 50+1)-(c.mem 12-1)).msb=decide waiting := by
    rw [signed_compare _ _ (by rw [advanced]; exact (by omega : 2*(k+1) ≤ w).trans_lt Nat.lt_two_pow_self)
      (by rw [block]; exact (by dsimp [r]; omega : 2*r ≤ w).trans_lt Nat.lt_two_pow_self),advanced,block]
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit Q ω projectionBitOps c (by rw [pc]; exact site.readBit)
  change mid.mem=regEval projectionBitOps c.mem at mem
  have atM : mid.pc=entry+6 := loc.trans (congrArg (·+6) pc)
  have num : (mid.mem 50).toNat=k+1 ∧ (mid.mem 51).toNat=y ∧ (mid.mem 55).msb=decide waiting := by
    rw [mem]
    exact ⟨advanced,val,sign⟩
  let z : Config w := {mid with pc:=if waiting then done else entry+7}
  have branch : run Q ω c 7=z := by
    rw [show 7=6+1 from rfl,run_succ]
    change step Q ω mid=_
    rw [step,atM,site.test]
    by_cases h : waiting <;> simp [z,num.2.2,h]
  have kept (j : ℕ) (away : j ∉ regCells projectionBitOps) : z.mem j=c.mem j := by
    change mid.mem j=_
    rw [mem]; exact regEval_preserves _ _ _ away
  have narrower : regCells projectionBitOps ⊆ projectionBitCells := by decide
  have used : z.written ⊆ c.written∪projectionBitCells :=
    writes.le.trans (Finset.union_subset_union_right narrower)
  have protect {u : Config w} (keep : ∀ j ∉ projectionBitCells,u.mem j=c.mem j) :
      ProjectionJobHeap u d (hashQ b) base jobs frames (hashPrime b) ⟨st,[]⟩ := by
    apply old.of_saved
    · intro j lo away; apply keep
      simp only [projectionBitCells,Finset.mem_insert,Finset.mem_singleton,not_or]
      omega
    · intro j; unfold readBit; rw [keep]
      have high:=safe.trans (Nat.le_add_right base (j/w))
      simp only [projectionBitCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  by_cases wait : waiting
  · dsimp only [e,ticks]
    rw [if_pos wait,branch]
    simp only [if_pos wait]
    have frame (j : ℕ) (hj : j ∉ projectionBitCells) := kept j (fun h=> hj (narrower h))
    exact ⟨by simp [z,wait],num.1,num.2.1,fun h=>(h wait).elim,fitY,protect frame,ins,outs,coins,frame,used⟩
  · have atZ : z.pc=entry+7 := by simp [z,wait]
    obtain ⟨atEnd,output,inp,out,coin,charge⟩:=reg_circuit Q ω projectionBitEmitOps z (by rw [atZ]; exact site.emit)
    let u:=run Q ω z 3
    change u.mem=regEval projectionBitEmitOps z.mem at output
    have result : (u.mem 16).toNat=y ∧ u.mem 50=0 ∧ u.mem 51=0 := by
      rw [output]; simpa [projectionBitEmitOps,regEval,Assignment.apply,RegOp.eval] using num.2.1
    have emittedCells : regCells projectionBitEmitOps ⊆ projectionBitCells := by decide
    have frame (j : ℕ) (away : j ∉ projectionBitCells) : u.mem j=c.mem j := by
      rw [output,regEval_preserves _ _ j (fun h=> away (emittedCells h))]
      exact kept j (fun h=> away (narrower h))
    have uCharge:=charge.le.trans (Finset.union_subset used (emittedCells.trans Finset.subset_union_right))
    dsimp only [e,ticks]
    rw [if_neg wait,show 10=7+3 from rfl,run_add,branch]
    simp only [if_neg wait]
    refine ⟨atEnd.trans (congrArg (·+3) atZ),congrArg BitVec.toNat result.2.1,congrArg BitVec.toNat result.2.2,
      fun _=> result.1,fitY,protect frame,inp.trans ins,out.trans outs,coin.trans coins,frame,uCharge⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPush -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem caller_outside_projection {w base jobs frames d q j : ℕ} (low : 38 ≤ j) (high : j < base) :
    j ∉ jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q := by
  have away (pos : ℕ) : j ∉ jobKernelCells w base pos d q := by
    rw [jobKernelCells,Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
    have ge:=Nat.le_add_right base (pos/w)
    omega
  exact fun m=>(Finset.mem_union.mp m).elim (away jobs) (away frames)

theorem run_projection_parser_bit_masked {Q : Program} {w d b base jobs frames entry done : ℕ}
    (site : ProjectionBitAt Q entry done) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (s : ProjectionParserWords) (old : ProjectionParserAt c d b base jobs frames s)
    (a : Bool) (bit : (c.mem 52).toNat=a.toNat) (limits : ProjectionLimits w d b base jobs frames) :
    let next:=projectionParserStep b d s a
    let region:=projectionParserCells w base jobs frames d (hashQ b)
    ∃ t,let z:=run Q ω c t
      z.pc=done ∧ ProjectionParserAt z d b base jobs frames next ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ProjectionBankFrame d (hashQ b) base jobs frames c z ∧ (∀ j ∉ region,z.mem j=c.mem j) ∧
      ∀ u ≤ t,(run Q ω c u).written ⊆ c.written∪region := by
  intro next region
  let waiting:=s.1.1+1 < hashQ b-1
  let ticks:=if waiting then 7 else 10
  let mid:=run Q ω c ticks
  let y:=bitStep s.1.2 a
  obtain ⟨target,counts,vals,emitted,fitY,heap,ins,outs,coins,keep,used⟩:=
    route_projection_bit site ω c pc s.2 old.heap a old.count old.value bit limits.ordinary limits.wide limits.safe
      old.countBound old.valueBound
  have target' : mid.pc=(if waiting then done else entry+10) := target
  have cnt : (mid.mem 50).toNat=(if waiting then s.1.1+1 else 0) := counts
  have val : (mid.mem 51).toNat=(if waiting then y else 0) := vals
  let pushCells:=jobKernelCells w base jobs d (hashQ b) ∪ jobKernelCells w base frames d (hashQ b)
  have rUse : mid.written ⊆ c.written∪region := used.trans (Finset.union_subset_union_right Finset.subset_union_left)
  have routeFrame : ProjectionBankFrame d (hashQ b) base jobs frames c mid := fun j _ _=> by
        unfold readBit; rw [keep]
        have high:=limits.safe.trans (Nat.le_add_right base (j/w))
        simp only [projectionBitCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  by_cases short : waiting
  · rw [if_pos short] at cnt val target'
    have yBound : y < 2^(s.1.1+1) := by
      have h:=old.valueBound
      cases a <;> simp only [y,bitStep,pow_succ,Bool.false_eq_true,if_false,if_true] <;> omega
    have shape : next=((s.1.1+1,y),s.2) := by simp only [next,projectionParserStep,parserWordStep,if_pos (show s.1.1+1 < hashQ b-1 from short),y]
    refine ⟨ticks,target',shape ▸ ⟨heap,cnt,val,short,yBound⟩,ins,outs,coins,routeFrame,
      fun j hj=> keep j (fun h=> hj (Finset.mem_union_left _ h)),
      fun u hu=>(run_written_mono Q ω c hu).trans rUse⟩
  · rw [if_neg short] at cnt val target'
    have bound : 3 ≤ w := by
      have qq : 2 ≤ hashQ b := by have := limits.ordinary; unfold hashQ; omega
      have := limits.wide
      omega
    obtain ⟨t,pcD,heapD,inD,outD,coinD,pushFrame,lived⟩:=run_projection_push_masked site.push ω mid target' s.2 heap
      (emitted short) fitY limits.apart bound limits.wide ((by decide : 38 ≤ 56).trans limits.safe)
      (prime_interval b limits.ordinary).2 limits.mulFit limits.countFit limits.endJobs limits.jobCap limits.endFrames
      limits.frameCap
    let z:=run Q ω mid t
    have held (j : ℕ) (away : j ∉ pushCells) : z.mem j=mid.mem j := (lived t le_rfl).2.1 j away
    have low : 0 < hashQ b-1 := (Nat.zero_le _).trans_lt old.countBound
    have shape : next=((0,0),pushWords (hashPrime b) d s.2 y) := by
      simp only [next,projectionParserStep,parserWordStep,if_neg (show ¬s.1.1+1 < hashQ b-1 from short),y,Nat.mod_eq_of_lt fitY]
    have finalRegs : ProjectionParserAt z d b base jobs frames next := by
      rw [shape]
      have safe:=limits.safe
      exact ⟨heapD,(congrArg BitVec.toNat (held 50 (caller_outside_projection (by decide) (by omega)))).trans cnt,
        (congrArg BitVec.toNat (held 51 (caller_outside_projection (by decide) (by omega)))).trans val,low,by change 0 < 2^0; decide⟩
    have allocated := (lived t le_rfl).1.trans (Finset.union_subset rUse
      (Finset.subset_union_right.trans (Finset.subset_union_right (s₁:=c.written) (s₂:=region))))
    refine ⟨ticks+t,?_⟩
    dsimp only
    rw [run_add]
    exact ⟨pcD,finalRegs,inD.trans ins,outD.trans outs,coinD.trans coins,routeFrame.trans pushFrame,
      fun j hj=>(held j (fun h=> hj (Finset.mem_union_right _ h))).trans (keep j (fun h=> hj (Finset.mem_union_left _ h))),
      fun u hu=>(run_written_mono Q ω c hu).trans (by rw [run_add]; exact allocated)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSavedDigits -/
section
namespace ExactPatternStream.HashProof
open DynBrooks CounterProof

private theorem lemma92ProjectionSavedDigits_low_join_lt {n d a b : Nat} (lo : a < n) (hi : b < d) : a+n*b < n*d := by
  have h:=Nat.mul_le_mul_left n hi
  rw [Nat.mul_succ] at h
  omega

theorem saved_field_bounds {q : Nat} {s : ProjectionParserWords} (first : s.2.2.1 < 2^q)
    (second : s.2.2.2 < 2^q) (count : s.1.1 < q-1) (value : s.1.2 < 2^s.1.1) :
    s.1.1 < 2^q ∧ s.1.2 < 2^q ∧ projectionSavedWord q s < 2^(4*q) := by
  have small : s.1.1 < 2^q := (show s.1.1 ≤ q by omega).trans_lt Nat.lt_two_pow_self
  have val := value.trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (show s.1.1 ≤ q by omega))
  have all:=lemma92ProjectionSavedDigits_low_join_lt first (lemma92ProjectionSavedDigits_low_join_lt second (lemma92ProjectionSavedDigits_low_join_lt small val))
  have exp : 2^(4*q)=(2^q)*((2^q)*((2^q)*(2^q))) := by
    rw [show 4*q=q+(q+(q+q)) by omega]
    simp only [Nat.pow_add]
  exact ⟨small,val,exp ▸ all⟩

theorem decode_saved_registers {w q : Nat} (data shift : BitVec w) (s : ProjectionParserWords)
    (word : data.toNat=projectionSavedWord q s) (width : shift.toNat=q)
    (fits : q < w) (first : s.2.2.1 < 2^q) (second : s.2.2.2 < 2^q)
    (count : s.1.1 < 2^q) :
    let radix:=(1:BitVec w) <<< shift.toNat
    let a:=data >>> shift.toNat
    let b:=a >>> shift.toNat
    let c:=b >>> shift.toNat
    (data%radix).toNat=s.2.2.1 ∧ (a%radix).toNat=s.2.2.2 ∧
      (b%radix).toNat=s.1.1 ∧ c.toNat=s.1.2 := by
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have pow : ((1:BitVec w) <<< q).toNat=2^q := by
    rw [BitVec.toNat_shiftLeft,one,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) fits)]
  have peel (a b N : Nat) (h : a < N) : (a+N*b)/N=b := by
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]
  simp only [width,BitVec.toNat_umod,pow,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,word,projectionSavedWord,
    peel _ _ _ first,peel _ _ _ second,peel _ _ _ count,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt first,
    Nat.mod_eq_of_lt second,Nat.mod_eq_of_lt count,and_self]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelPause -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

private theorem lemma92ProjectionLabelPause_encode_saved_registers {w q : Nat} (a b cnt val : BitVec w)
    (s : ProjectionParserWords) (first : a.toNat=s.2.2.1) (second : b.toNat=s.2.2.2)
    (count : cnt.toNat=s.1.1) (value : val.toNat=s.1.2)
    (fit : projectionSavedWord q s < 2^w) :
    ((((((val <<< q)+cnt) <<< q)+b) <<< q)+a).toNat=projectionSavedWord q s := by
  let N:=2^q
  let v1:=s.1.1+N*s.1.2
  let v2:=s.2.2.2+N*v1
  have growth (x y : Nat) : x ≤ y+N*x :=
    (Nat.le_mul_of_pos_left x (Nat.two_pow_pos q)).trans (Nat.le_add_left ..)
  have v2Bound : v2 < 2^w := (growth v2 s.2.2.1).trans_lt fit
  have v1Bound : v1 < 2^w := (growth v1 s.2.2.2).trans_lt v2Bound
  have join (u v : BitVec w) (h : v.toNat+N*u.toNat < 2^w) :
      ((u <<< q)+v).toNat=v.toNat+N*u.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    change (u.toNat*N%2^w+v.toNat)%2^w=_
    rw [Nat.mul_comm _ N,Nat.mod_eq_of_lt ((Nat.le_add_left ..).trans_lt h),Nat.add_comm,Nat.mod_eq_of_lt h]
  have one : ((val <<< q)+cnt).toNat=v1 := by rw [join _ _ (by rw [count,value]; exact v1Bound),count,value]
  have two : ((((val <<< q)+cnt) <<< q)+b).toNat=v2 := by
    rw [join _ _ (by rw [second,one]; exact v2Bound),second,one]
  rw [join _ _ (by rw [first,two]; exact fit),first,two]
  rfl

theorem pause_projection_label {P : Program} {w d b base jobs frames entry : Nat}
    (site : PauseLabelAt P entry) (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (s : ProjectionParserWords) (old : ProjectionParserAt c d b base jobs frames s)
    (limits : ProjectionLimits w d b base jobs frames) (safe : 58 ≤ base)
    (gap : frames+d*(4*hashQ b+2)+4*hashQ b ≤ jobs)
    (first : s.2.2.1 < 2^hashQ b) (second : s.2.2.2 < 2^hashQ b) :
    let q:=hashQ b
    let offset:=frames+d*(4*q+2)
    let cells:=pauseLabelCells base offset w
    let z:=run P ω c 41
    z.pc=entry+41 ∧ SavedProjectionAt z d b base jobs frames s ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j, j < offset ∨ offset+4*q ≤ j → readBit z.mem base j=readBit c.mem base j) ∧
    (∀ j ∉ cells,z.mem j=c.mem j) ∧ ∀ u ≤ 41,(run P ω c u).written⊆c.written∪cells := by
  intro q offset cells z
  let a:=run P ω c 14
  let e:=run P ω a 26
  let v:=e.assign 12 (e.mem 19)
  obtain ⟨loc,mem,ins,outs,coins,written⟩:=reg_circuit P ω pauseLabelArgs c (by rw [pc]; exact site.args)
  have atA : a.pc=entry+14 := loc.trans (congrArg (·+14) pc)
  change a.mem=regEval pauseLabelArgs c.mem at mem
  have wide : 4*q+2 ≤ w := limits.wide
  have qq : 2 ≤ q := by dsimp [q,hashQ]; have:=limits.ordinary; omega
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have two : ((1:BitVec w)+1).toNat=2 := by
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by have:=Nat.lt_two_pow_self (n:=w); omega)]
  have r : JobLoopRegs c d q base jobs frames (hashPrime b) := old.heap.regs
  have endFit : offset < 2^w := limits.endFrames
  have off : (c.mem 31+c.mem 17*c.mem 23).toNat=offset := by
    have mulFit : d*(4*q+2) < 2^w := (Nat.le_add_left _ frames).trans_lt endFit
    rw [BitVec.toNat_add,BitVec.toNat_mul,r.depth,r.stride,r.framesAt,Nat.mod_eq_of_lt mulFit,Nat.mod_eq_of_lt endFit]
  have width : (c.mem 23-(1+1)).toNat=4*q := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,two,r.stride]; omega),r.stride,two]; omega
  have bounds:=saved_field_bounds first second old.countBound old.valueBound
  have code:=lemma92ProjectionLabelPause_encode_saved_registers (c.mem 36) (c.mem 37) (c.mem 50) (c.mem 51) s
    old.heap.first old.heap.second old.count old.value (bounds.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 4*q ≤ w)))
  have abi : (a.mem 1).toNat=offset ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=4*q ∧
      a.mem 19=c.mem 12 ∧ (a.mem 15).toNat=projectionSavedWord q s := by
    rw [mem]
    simpa [pauseLabelArgs,regEval,Assignment.apply,RegOp.eval,r.shift] using
      And.intro off (And.intro r.word (And.intro r.area (And.intro width (And.intro (rfl : c.mem 12=c.mem 12) code))))
  obtain ⟨ePc,inE,outE,coinE,field,keepE,usedE⟩:=inline_packed_field_store site.store ω a atA
    (by omega) (by omega : 4*q ≤ w) abi.1 abi.2.1 abi.2.2.1 abi.2.2.2.1 (by omega) limits.frameCap
  have locE : e.pc=entry+40 := ePc
  have ran : z=v := by
    change run P ω c ((14+26)+1)=_
    rw [run_succ,run_add P ω c 14 26]; change step P ω e=_
    rw [step,locE,site.restore]
    simp [v]
  have highA (j) (h : j∉regCells pauseLabelArgs) : a.mem j=c.mem j := by
    rw [mem]; exact regEval_preserves _ _ _ h
  have atHeap : regCells pauseLabelArgs ⊆ Finset.range 20 := by decide
  have bitA (j : Nat) : readBit a.mem base j=readBit c.mem base j := by
    have far:=safe.trans (Nat.le_add_right base (j/w))
    unfold readBit; rw [highA]
    exact fun h=> Nat.not_lt_of_ge (show 20 ≤ base+j/w by omega) (Finset.mem_range.mp (atHeap h))
  have keptV (j : Nat) (h : j ≠ 12) : v.mem j=e.mem j := Function.update_of_ne h _ _
  have exactBits (j : Nat) : readBit v.mem base j=if offset ≤ j ∧ j < offset+4*q then
      (projectionSavedWord q s).testBit (j-offset) else readBit c.mem base j := by
    have eq : readBit v.mem base j=readBit e.mem base j := by
      have far:=safe.trans (Nat.le_add_right base (j/w))
      unfold readBit; rw [keptV]; omega
    rw [eq,field]
    split
    · exact congrArg (fun n:Nat=> n.testBit (j-offset)) abi.2.2.2.2.2
    · exact bitA j
  have away (j : Nat) (h : j < offset ∨ offset+4*q ≤ j) : readBit v.mem base j=readBit c.mem base j := by
    rw [exactBits,if_neg (by omega)]
  have wrd (j : Nat) (h : j∉cells) : v.mem j=c.mem j := by
    simp only [cells,pauseLabelCells,Finset.mem_insert,Finset.mem_union,not_or] at h
    exact (keptV j h.1).trans ((keepE j h.2.2).trans (highA j h.2.1))
  have free (j : Nat) (low : 16 ≤ j) (high : j < base) : j∉putFieldCells base offset w := by
    have ge := Nat.le_add_right base (offset/w)
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have saved (j : Nat) (lo : 16 ≤ j) (hi : j < base) (untouched : j∉regCells pauseLabelArgs) :=
    congrArg BitVec.toNat ((keptV j (by omega)).trans ((keepE j (free j lo hi)).trans (highA j untouched)))
  have restored : (v.mem 12).toNat=q := by
    change (Function.update e.mem 12 (e.mem 19) 12).toNat=_
    rw [Function.update_self,keepE 19 (free _ (by decide) (by omega)),abi.2.2.2.2.1,r.shift]
  have regV : JobLoopRegs v d q base jobs frames (hashPrime b) :=
    ⟨restored,(saved 17 (by decide) (by omega) (by decide)).trans r.depth,
     (saved 21 (by decide) (by omega) (by decide)).trans r.word,(saved 22 (by decide) (by omega) (by decide)).trans r.area,
     (saved 23 (by decide) (by omega) (by decide)).trans r.stride,(saved 30 (by decide) (by omega) (by decide)).trans r.originAt,
     (saved 31 (by decide) (by omega) (by decide)).trans r.framesAt,(saved 32 (by decide) (by omega) (by decide)).trans r.modulus⟩
  have im : SavedProjectionAt v d b base jobs frames s := by
    refine ⟨regV,?_,?_,old.heap.length,old.heap.fits,first,second,old.countBound,old.valueBound,?_,trivial⟩
    · intro idx f found j bound
      apply Eq.trans _ (old.heap.frameBank idx f found j bound)
      apply away
      left
      have index := (List.getElem?_eq_some_iff.mp found).1.trans_le old.heap.length.le
      have lim:=Nat.mul_le_mul_right (4*q+2) index
      rw [Nat.succ_mul] at lim
      change j < 4*q+2 at bound
      change frames+idx*(4*q+2)+j < frames+d*(4*q+2)
      omega
    · intro j hj
      exact (away _ (Or.inr (gap.trans (Nat.le_add_right ..)))).trans (old.heap.jobBank j hj)
    · intro j hj
      change j < 4*q at hj
      change readBit v.mem base (offset+j)=(projectionSavedWord q s).testBit j
      rw [exactBits,if_pos (by omega),Nat.add_sub_cancel_left]
  have earlier : a.written⊆c.written∪cells := by
    change (run P ω c pauseLabelArgs.length).written⊆_
    rw [written]
    exact Finset.union_subset_union_right (Finset.subset_union_left.trans (Finset.subset_insert ..))
  have finish:= (usedE 26 le_rfl).trans (Finset.union_subset earlier
    ((Finset.subset_union_right.trans (Finset.subset_insert ..)).trans (Finset.subset_union_right (s₁:=c.written) (s₂:=cells))))
  have allocated : v.written⊆c.written∪cells := Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_self ..),finish⟩
  rw [ran]
  exact ⟨congrArg (·+1) locE,im,inE.trans ins,outE.trans outs,coinE.trans coins,away,wrd,
    fun u hu=>(run_written_mono P ω c hu).trans (show z.written⊆_ by rw [ran]; exact allocated)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelResume -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem resume_projection_label {P : Program} {w d b base jobs frames entry : Nat}
    (site : ResumeLabelAt P entry) (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (s : ProjectionParserWords) (old : SavedProjectionAt c d b base jobs frames s)
    (limits : ProjectionLimits w d b base jobs frames) (safe : 58 ≤ base) :
    let z:=run P ω c 34
    z.pc=entry+34 ∧ ProjectionParserAt z d b base jobs frames s ∧ z.mem 56=c.mem 37 ∧ z.mem 57=c.mem 46 ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j∉resumeLabelCells,z.mem j=c.mem j) ∧ z.written⊆c.written∪resumeLabelCells := by
  let q:=hashQ b
  let offset:=frames+d*(4*q+2)
  let a:=run P ω c 9
  obtain ⟨aPC,aMem,inA,outA,coinA,aWrites⟩:=reg_circuit P ω resumeLabelArgs c (by rw [pc]; exact site.args)
  have atA : a.pc=entry+9 := aPC.trans (congrArg (·+9) pc)
  change a.mem=regEval resumeLabelArgs c.mem at aMem
  have cap : frames+d*(4*q+2)<2^w := limits.endFrames
  have qq : 2 ≤ q := by dsimp [q,hashQ]; have := limits.ordinary; omega
  have wide : 4*q+2 ≤ w := limits.wide
  have limit:=Nat.lt_two_pow_self (n:=w)
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  have str : (c.mem 23).toNat=4*q+2 := old.regs.stride
  have off : (c.mem 31+c.mem 17*c.mem 23).toNat=offset := by
    rw [BitVec.toNat_add,BitVec.toNat_mul,old.regs.depth,str,old.regs.framesAt,Nat.mod_eq_of_lt (show d*(4*q+2) < 2^w by omega),Nat.mod_eq_of_lt cap]
  have width : (c.mem 23-(1+1)).toNat=4*q := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,two,str]; omega),str,two]; omega
  have abi : (a.mem 1).toNat=offset ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=4*q ∧
      a.mem 56=c.mem 37 ∧ a.mem 57=c.mem 46 := by
    rw [aMem]
    simpa [resumeLabelArgs,regEval,Assignment.apply,RegOp.eval] using
      And.intro off (And.intro old.regs.word (And.intro old.regs.area (And.intro width (show c.mem 37=c.mem 37 ∧ c.mem 46=c.mem 46 from ⟨rfl,rfl⟩))))
  have keepA (j : Nat) (avoid : j∉regCells resumeLabelArgs) : a.mem j=c.mem j := by
    rw [aMem]; exact regEval_preserves _ _ _ avoid
  have highA (j : Nat) : readBit a.mem base j=readBit c.mem base j := by
    unfold readBit
    have far:=safe.trans (Nat.le_add_right base (j/w))
    rw [keepA _ (fun h=> Nat.not_lt_of_ge far (Finset.mem_range.mp ((by decide : regCells resumeLabelArgs⊆Finset.range 58) h)))]
  have bounds:=saved_field_bounds old.first old.second old.countBound old.valueBound
  have saved : SlotsAt a.mem base offset (4*q) [projectionSavedWord q s] :=
    ⟨fun j hj=>(highA _).trans (old.controls.1 j hj),trivial⟩
  let e:=run P ω a 16
  obtain ⟨ePC,inE,outE,coinE,bits,keepE,eUsed⟩:=inline_packed_field_read site.load ω a atA (by omega)
    (by omega : 4*q ≤ w) abi.1 abi.2.1 abi.2.2.1 abi.2.2.2.1 (by omega) limits.frameCap
  have atE : e.pc=entry+25 := ePC
  have eqWord:=slot_read_exact [] saved bounds.2.2 _ bits
  have num : (e.mem 7).toNat=projectionSavedWord q s := by
    rw [show e.mem 7=_ from eqWord,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (bounds.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 4*q ≤ w)))]
  have field : (e.mem 12).toNat=q :=
    (congrArg BitVec.toNat ((keepE 12 (by decide)).trans (keepA 12 (by decide)))).trans old.regs.shift
  have decode:=decode_saved_registers (e.mem 7) (e.mem 12) s num field (by omega) old.first old.second bounds.1
  let z:=run P ω e 9
  obtain ⟨zPC,zMem,inZ,outZ,coinZ,zWrites⟩:=reg_circuit P ω resumeLabelDecode e (by rw [atE]; exact site.decode)
  change z.mem=regEval resumeLabelDecode e.mem at zMem
  have values : (z.mem 36).toNat=s.2.2.1 ∧ (z.mem 37).toNat=s.2.2.2 ∧
      (z.mem 50).toNat=s.1.1 ∧ (z.mem 51).toNat=s.1.2 := by
    rw [zMem]
    simpa [resumeLabelDecode,regEval,Assignment.apply,RegOp.eval] using decode
  have keepZ (j : Nat) (avoid : j∉regCells resumeLabelDecode) : z.mem j=e.mem j := by
    rw [zMem]; exact regEval_preserves _ _ _ avoid
  have keep (j : Nat) (avoid : j∉resumeLabelCells) : z.mem j=c.mem j := by
    simp only [resumeLabelCells,Finset.mem_union,not_or] at avoid
    exact (keepZ _ avoid.2).trans ((keepE _ avoid.1.2).trans (keepA _ avoid.1.1))
  have inum (j : Nat) (avoid : j∉resumeLabelCells) := congrArg BitVec.toNat (keep j avoid)
  have high (j : Nat) : readBit z.mem base j=readBit c.mem base j := by
    unfold readBit
    have far:=safe.trans (Nat.le_add_right base (j/w))
    rw [keep _ (fun h=> Nat.not_lt_of_ge far (Finset.mem_range.mp ((by decide : resumeLabelCells⊆Finset.range 58) h)))]
  have r:=old.regs
  have newRegs : JobLoopRegs z d q base jobs frames (hashPrime b) :=
    ⟨(inum 12 (by decide)).trans r.shift,(inum 17 (by decide)).trans r.depth,(inum 21 (by decide)).trans r.word,
     (inum 22 (by decide)).trans r.area,(inum 23 (by decide)).trans r.stride,(inum 30 (by decide)).trans r.originAt,
     (inum 31 (by decide)).trans r.framesAt,(inum 32 (by decide)).trans r.modulus⟩
  have inv : JobInvariant d (hashPrime b) (⟨s.2,[]⟩ : ProjectionJobs ProjectionWords) := by
    simp [JobInvariant,orderedJobs,boundedJobs,jobsAt]
  have state : ProjectionParserAt z d b base jobs frames s :=
    ⟨⟨newRegs,fun i f k j h=>(high _).trans (old.frameBank i f k j h),fun j h=>(high _).trans (old.jobBank j h),
      values.1,values.2.1,old.length,old.fits,inv⟩,values.2.2.1,values.2.2.2,old.countBound,old.valueBound⟩
  have runZ : run P ω c 34=z := by
    rw [show 34=(9+16)+9 by decide,run_add P ω c (9+16) 9,run_add P ω c 9 16]
  have aFoot : a.written⊆c.written∪resumeLabelCells := by
    change (run P ω c resumeLabelArgs.length).written⊆_
    rw [aWrites]
    exact Finset.union_subset_union_right (Finset.subset_union_left.trans Finset.subset_union_left)
  have eFoot : e.written⊆c.written∪resumeLabelCells :=
    (eUsed 16 le_rfl).trans (Finset.union_subset aFoot ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right))
  dsimp only
  rw [runZ]
  refine ⟨zPC.trans (congrArg (·+9) atE),state,(keepZ 56 (by decide)).trans ((keepE 56 (by decide)).trans abi.2.2.2.2.1),
    (keepZ 57 (by decide)).trans ((keepE 57 (by decide)).trans abi.2.2.2.2.2),inZ.trans (inE.trans inA),
    outZ.trans (outE.trans outA),coinZ.trans (coinE.trans coinA),keep,?_⟩
  change (run P ω e resumeLabelDecode.length).written⊆_
  rw [zWrites]
  exact Finset.union_subset eFoot (Finset.subset_union_right.trans Finset.subset_union_right)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserResidueBounds -/
section
namespace ExactPatternStream.HashProof

theorem push_terminal_bounds {p : Nat} (d : Nat) (s : ProjectionWords) (x : Nat)
    (xFit : x < p) (left : s.2.1 < p) (right : s.2.2 < p) :
    (pushWords p d s x).2.1 < p ∧ (pushWords p d s x).2.2 < p := by
  induction d generalizing s x with
  | zero => exact ⟨right,xFit⟩
  | succ d ih =>
    obtain ⟨_|⟨f,fs⟩,out⟩:=s
    · exact ⟨right,xFit⟩
    by_cases zero : f.count=0
    · simpa only [pushWords,if_pos zero] using And.intro left right
    by_cases one : f.count=1
    · simpa only [pushWords,if_neg zero,if_pos one] using And.intro left right
    let a:=coordinate p x f.alpha f.first
    let b:=coordinate p x f.beta f.second
    have ha : a < p := Nat.mod_lt _ (Nat.zero_lt_of_lt xFit)
    have hb : b < p := Nat.mod_lt _ (Nat.zero_lt_of_lt xFit)
    have first:=ih (fs,out) a ha left right
    simpa only [pushWords,if_neg zero,if_neg one] using ih (pushWords p d (fs,out) a) b hb first.1 first.2

theorem parser_residue_bounds {b d : Nat} (bits : List Bool) (s : ProjectionParserWords)
    (l : s.2.2.1 < hashPrime b) (r : s.2.2.2 < hashPrime b) :
    let next:=bits.foldl (projectionParserStep b d) s
    next.2.2.1 < hashPrime b ∧ next.2.2.2 < hashPrime b := by
  induction bits generalizing s with
  | nil => exact ⟨l,r⟩
  | cons x more ih =>
    let next:=projectionParserStep b d s x
    have field : next.2.2.1 < hashPrime b ∧ next.2.2.2 < hashPrime b := by
      by_cases small : s.1.1+1 < hashQ b-1
      · simpa only [next,projectionParserStep,parserWordStep,if_pos small] using And.intro l r
      · simpa only [next,projectionParserStep,parserWordStep,if_neg small] using
          push_terminal_bounds d s.2 (bitStep s.1.2 x % hashPrime b) (Nat.mod_lt _ (hashPrime_prime b).pos) l r
    exact ih next field.1 field.2

theorem key_terminal_fits {b d : Nat} (hb : 4 ≤ b) (bits : List Bool) (seeds : List (Nat×Nat)) :
    let next:=bits.foldl (projectionParserStep b d) ((0,0),initWords seeds)
    next.2.2.1 < 2^hashQ b ∧ next.2.2.2 < 2^hashQ b := by
  have h:=parser_residue_bounds (b:=b) (d:=d) bits ((0,0),initWords seeds) (hashPrime_prime b).pos (hashPrime_prime b).pos
  have upper:=(prime_interval b hb).2
  exact ⟨h.1.trans_le upper,h.2.trans_le upper⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionWordLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionWordLoop_parser_same_high {w d b base jobs frames : ℕ} {s : ProjectionParserWords} {c e : Config w}
    (old : ProjectionParserAt c d b base jobs frames s) (safe : 58 ≤ base)
    (keep : ∀ j ∉ projectionWordCells,e.mem j=c.mem j) : ProjectionParserAt e d b base jobs frames s := by
  refine ⟨old.heap.of_saved ?_ ?_,(congrArg BitVec.toNat (keep 50 (by decide))).trans old.count,
    (congrArg BitVec.toNat (keep 51 (by decide))).trans old.value,old.countBound,old.valueBound⟩
  · intro j low away; apply keep
    simp only [projectionWordCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  · intro j; unfold readBit; rw [keep]
    have ge:=safe.trans (Nat.le_add_right base (j/w))
    simp only [projectionWordCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega

private theorem lemma92ProjectionWordLoop_read_projection_word {P : Program} {w entry done n : ℕ} (site : ProjectionWordAt P entry done)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry) (rem : (c.mem 57).toNat=n)
    (small : 2*n < 2^w) (hw : 0 < w) :
    let t:=if n=0 then 3 else 6
    let z:=run P ω c t
    z.pc=(if n=0 then done else entry+6) ∧ (z.mem 57).toNat=n-1 ∧
    (n ≠ 0 → z.mem 52=(c.mem 56 >>> (n-1)) &&& 1) ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j ∉ projectionWordCells,z.mem j=c.mem j) ∧ z.written ⊆ c.written∪projectionWordCells := by
  let a:=run P ω c 2
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω projectionWordCount c (by rw [pc]; exact site.count)
  change a.mem=regEval projectionWordCount c.mem at mem
  have atA : a.pc=entry+2 := loc.trans (congrArg (·+2) pc)
  have r54 : a.mem 54=c.mem 57-1 := by rw [mem]; rfl
  have signed : (a.mem 54).msb=decide (n=0) := by
    rw [r54,header_zero_test hw _ (by rwa [rem]),rem]
  let e : Config w :={a with pc:=if n=0 then done else entry+3}
  have branched : run P ω c 3=e := by
    rw [show 3=2+1 from rfl,run_succ]; change step P ω a=_
    rw [step,atA,site.test]; by_cases h : n=0 <;> simp [signed,e,h]
  have saved (j : ℕ) (away : j ∉ regCells projectionWordCount) : e.mem j=c.mem j := by
    change a.mem j=_; rw [mem]; exact regEval_preserves _ _ _ away
  have cset : regCells projectionWordCount ⊆ projectionWordCells := by decide
  have eUse : e.written ⊆ c.written∪projectionWordCells := writes.le.trans (Finset.union_subset_union_right cset)
  dsimp only
  by_cases zero : n=0
  · rw [if_pos zero,branched,if_pos zero]
    exact ⟨by simp [e,zero],by rw [saved 57 (by decide),rem,zero],fun h=>(h zero).elim,
      ins,outs,coins,fun j hj=> saved _ (fun h=> hj (cset h)),eUse⟩
  · rw [if_neg zero,if_neg zero]
    have atE : e.pc=entry+3 := by simp [e,zero]
    obtain ⟨doneAt,words,inp,out,coin,alloc⟩:=reg_circuit P ω projectionWordSelect e (by rw [atE]; exact site.pick)
    let z:=run P ω e 3
    change z.mem=regEval projectionWordSelect e.mem at words
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    have remain : (e.mem 54).toNat=n-1 := by
      change (a.mem 54).toNat=_
      rw [r54,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one,rem]; omega),one,rem]
    have unit : e.mem 53=1 := by change a.mem 53=_; rw [mem]; rfl
    have c56:=saved 56 (by decide)
    have lower : (z.mem 57).toNat=n-1 ∧ z.mem 52=(c.mem 56 >>> (n-1)) &&& 1 := by
      rw [words]
      simpa [projectionWordSelect,regEval,Assignment.apply,RegOp.eval,remain,unit,c56] using remain
    have eset : regCells projectionWordSelect ⊆ projectionWordCells := by decide
    rw [show 6=3+3 from rfl,run_add,branched]
    refine ⟨doneAt.trans (congrArg (·+3) atE),lower.1,fun _=> lower.2,inp.trans ins,out.trans outs,coin.trans coins,?_,
      alloc.le.trans (Finset.union_subset eUse (eset.trans Finset.subset_union_right))⟩
    intro j hj; change z.mem j=_; rw [words,regEval_preserves _ _ _ (fun h=> hj (eset h))]
    exact saved _ (fun h=> hj (cset h))

theorem run_projection_word_masked {P : Program} {w d b base jobs frames entry done : ℕ}
    (site : ProjectionWordAt P entry done) (ω : ℕ → BitVec w) (limits : ProjectionLimits w d b base jobs frames)
    (safe : 58 ≤ base) (xs : List Bool) (word : BitVec w)
    (bits : ∀ j < xs.length,((word >>> (xs.length-1-j)) &&& 1).toNat=(xs.getD j false).toNat)
    (width : xs.length ≤ w)
    (c : Config w) (pc : c.pc=entry) (s : ProjectionParserWords) (old : ProjectionParserAt c d b base jobs frames s)
    (value : c.mem 56=word) (count : (c.mem 57).toNat=xs.length) :
    let region:=projectionWordCells∪projectionParserCells w base jobs frames d (hashQ b)
    ∃ t, let z:=run P ω c t
      z.pc=done ∧ ProjectionParserAt z d b base jobs frames (xs.foldl (projectionParserStep b d) s) ∧
      z.mem 56=word ∧ (z.mem 57).toNat=0 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ProjectionBankFrame d (hashQ b) base jobs frames c z ∧ (∀ j ∉ region,z.mem j=c.mem j) ∧ ∀ u ≤ t,(run P ω c u).written ⊆ c.written∪region := by
  intro region
  have wpos : 0 < w := by have := limits.wide; omega
  have limit (n : ℕ) (hn : n ≤ w) : 2*n < 2^w := by
    have qq : 2 ≤ hashQ b := by have := limits.ordinary; unfold hashQ; omega
    have hw : 3 ≤ w := by have := limits.wide; omega
    have wt : 2*w < 2^w := by
      obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hw
      rw [hk,Nat.pow_add]
      have power := Nat.lt_two_pow_self (n:=k)
      omega
    omega
  have held (j : ℕ) (lo : 56 ≤ j) (hi : j ≤ 57) : j ∉ projectionParserCells w base jobs frames d (hashQ b) := by
    have away:=caller_outside_projection (w:=w) (jobs:=jobs) (frames:=frames) (d:=d) (q:=hashQ b)
      (show 38 ≤ j by omega) (show j < base by omega)
    change j ∉ projectionBitCells∪_
    rw [Finset.mem_union,not_or]
    exact ⟨by simp only [projectionBitCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega,away⟩
  have headerFrame {a z : Config w} (frame : ∀ j ∉ projectionWordCells,z.mem j=a.mem j) :
      ProjectionBankFrame d (hashQ b) base jobs frames a z := fun j _ _=> by
        unfold readBit; rw [frame]
        have high:=safe.trans (Nat.le_add_right base (j/w))
        simp only [projectionWordCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  induction xs generalizing c s with
  | nil =>
    obtain ⟨doneAt,zero,_,ins,outs,coins,frame,used⟩:=
      lemma92ProjectionWordLoop_read_projection_word site ω c pc count (limit 0 width) wpos
    have endReg : ProjectionParserAt (run P ω c 3) d b base jobs frames s := lemma92ProjectionWordLoop_parser_same_high old safe frame
    exact ⟨3,doneAt,endReg,(frame 56 (by decide)).trans value,zero,ins,outs,coins,headerFrame frame,
      fun j hj=> frame j (fun h=> hj (Finset.mem_union_left _ h)),fun u hu=>(run_written_mono P ω c hu).trans
        (used.trans (Finset.union_subset_union_right Finset.subset_union_left))⟩
  | cons a xs ih =>
    let l:=xs.length+1
    obtain ⟨ready,remain,picked,insA,outsA,coinA,keepA,usedA⟩:=
      lemma92ProjectionWordLoop_read_projection_word site ω c pc count (limit l width) wpos
    let m:=run P ω c 6
    have nz : l ≠ 0 := Nat.succ_ne_zero _
    have atM : m.pc=entry+6 := by simpa only [show (a::xs).length=l from rfl,if_neg nz] using ready
    have pick : (m.mem 52).toNat=a.toNat := by
      have get:=congrArg BitVec.toNat (picked nz)
      rw [value] at get
      exact get.trans (by simpa only [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,List.getD_cons_zero] using bits 0 (by simp))
    have savedA (j : ℕ) (h : j ∉ projectionWordCells) : m.mem j=c.mem j := keepA j h
    have nextReg : ProjectionParserAt m d b base jobs frames s := lemma92ProjectionWordLoop_parser_same_high old safe savedA
    obtain ⟨v,loop,machine,inB,outB,coinB,maskB,keepB,useB⟩:=run_projection_parser_bit_masked site.parse ω m atM s nextReg a pick limits
    let e:=run P ω m v
    have n56 : e.mem 56=word := (keepB 56 (held _ (by decide) (by decide))).trans ((savedA 56 (by decide)).trans value)
    have n57 : (e.mem 57).toNat=xs.length :=
      (congrArg BitVec.toNat (keepB 57 (held _ (by decide) (by decide)))).trans (by simpa only [List.length_cons,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] using remain)
    have later (j : ℕ) (hj : j < xs.length) : ((word >>> (xs.length-1-j)) &&& 1).toNat=(xs.getD j false).toNat := by
      have eq:=bits (j+1) (by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using hj)
      simpa only [List.length_cons,Nat.add_sub_cancel,List.getD_cons_succ,show xs.length-(j+1)=xs.length-1-j by omega] using eq
    obtain ⟨t,doneAt,rest,w56,w57,inC,outC,coinC,maskC,keepC,usedC⟩:=
      ih later ((Nat.le_succ xs.length).trans width) e loop _ machine n56 n57
    have aCharge : m.written ⊆ c.written∪region := usedA.trans (Finset.union_subset_union_right Finset.subset_union_left)
    have bCharge : e.written ⊆ c.written∪region :=
      (useB v le_rfl).trans (Finset.union_subset aCharge (Finset.subset_union_right.trans Finset.subset_union_right))
    have cCharge := (usedC t le_rfl).trans (Finset.union_subset bCharge Finset.subset_union_right)
    refine ⟨6+(v+t),?_⟩
    dsimp only
    rw [run_add,run_add]
    exact ⟨doneAt,rest,w56,w57,inC.trans (inB.trans insA),outC.trans (outB.trans outsA),coinC.trans (coinB.trans coinA),
      ((headerFrame savedA).trans maskB).trans maskC,fun j hj=>(keepC j hj).trans ((keepB j (fun h=> hj (Finset.mem_union_right _ h))).trans
        (savedA j (fun h=> hj (Finset.mem_union_left _ h)))),
      fun u hu=>(run_written_mono P ω c hu).trans (by rw [run_add,run_add]; exact cCharge)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCodedWord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

theorem run_projection_label_masked {Q : Program} {w d b base jobs frames entry done σ m i : ℕ}
    (site : ProjectionWordAt Q entry done) (ω : ℕ → BitVec w) (limits : ProjectionLimits w d b base jobs frames)
    (safe : 58 ≤ base) (previous : List Label) (x : Label) (coded : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) (c : Config w) (pc : c.pc=entry) (initial : ProjectionParserWords)
    (old : ProjectionParserAt c d b base jobs frames ((keyOf σ m i previous).foldl (projectionParserStep b d) initial))
    (value : c.mem 56=packedLabelWord w σ m i x) (count : (c.mem 57).toNat=levelBits σ m i) :
    let region:=projectionWordCells∪projectionParserCells w base jobs frames d (hashQ b)
    ∃ t, let z:=run Q ω c t
      z.pc=done ∧ ProjectionParserAt z d b base jobs frames
        ((keyOf σ m i (previous++[x])).foldl (projectionParserStep b d) initial) ∧
      z.mem 56=packedLabelWord w σ m i x ∧ (z.mem 57).toNat=0 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ProjectionBankFrame d (hashQ b) base jobs frames c z ∧ (∀ j ∉ region,z.mem j=c.mem j) ∧ ∀ u ≤ t,(run Q ω c u).written ⊆ c.written∪region := by
  intro region
  have width:=code_width coded
  have bits (j : ℕ) (hj : j < (codeLabel σ m i x).length) :=
    packed_label_shift_mask coded fit j (hj.trans_eq width)
  have machine:=run_projection_word_masked site ω limits safe (codeLabel σ m i x) _ (fun j hj=> by
    simpa only [width] using bits j hj) (width.trans_le fit) c pc _ old value (count.trans width.symm)
  simpa only [keyOf,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.foldl_append]
    using machine

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushValues -/
section
namespace ExactPatternStream.HashProof

theorem flush_frame_record {q p : Nat} (f : ProjectionFrame) (fits : f.Fits p) (field : p ≤ 2^q) :
    packedFrameValue q f % 2^(2+f.count*q)=packedJobRecord q 0 (flushFrameJobs f) := by
  have first := fits.first_lt.trans_le field
  have second := fits.second_lt.trans_le field
  have limit := fits.count_le
  have low (a b k : Nat) (h : a < b) : (a+b*k)%b=a := by simp [Nat.add_mod,Nat.mod_eq_of_lt h]
  by_cases zero : f.count=0
  · simp [packedFrameValue,flushFrameJobs,flushFrameInputs,packedJobRecord,frameDigits,jobsAt,zero]
  by_cases one : f.count=1
  · simp only [packedFrameValue,one,Nat.one_mul,Nat.pow_add,show 2^2=4 by decide]
    have parts : frameDigits q 1 f.first f.second f.alpha f.beta=
        (1+4*f.first)+(4*2^q)*(f.second+2^q*(f.alpha+2^q*f.beta)) := by
      unfold frameDigits; ring
    rw [parts,low _ _ _ (by omega)]
    simp [flushFrameJobs,flushFrameInputs,packedJobRecord,frameDigits,jobsAt,one]
  have two : f.count=2 := by omega
  simp only [packedFrameValue,two,Nat.pow_add,show 2^2=4 by decide]
  have square : 2^(2*q)=(2^q)*(2^q) := by rw [Nat.two_mul,Nat.pow_add]
  have bound := Nat.mul_le_mul_left (2^q) second
  rw [Nat.mul_succ] at bound
  have fitsLow : 2+4*(f.first+2^q*f.second) < 4*((2^q)*(2^q)) := by omega
  have parts : frameDigits q 2 f.first f.second f.alpha f.beta=
      (2+4*(f.first+2^q*f.second))+(4*((2^q)*(2^q)))*(f.alpha+2^q*f.beta) := by
    unfold frameDigits; ring
  rw [parts,square,low _ _ _ fitsLow]
  simp [flushFrameJobs,flushFrameInputs,packedJobRecord,frameDigits,jobsAt,two]

theorem flush_frame_invariant {d p : Nat} (f : ProjectionFrame) (fit : f.Fits p) (st : ProjectionWords) :
    JobInvariant d p ⟨st,flushFrameJobs f⟩ := by
  have first:=fit.first_lt
  have second:=fit.second_lt
  by_cases zero : f.count=0
  · simp [JobInvariant,flushFrameJobs,flushFrameInputs,zero,orderedJobs,boundedJobs,jobsAt]
  by_cases two : f.count=2
  · refine ⟨by simp [flushFrameJobs,flushFrameInputs,two,orderedJobs],?_,?_⟩
    · intro i
      by_cases h : i=0 <;> simp [flushFrameJobs,flushFrameInputs,two,jobsAt,h]
    · intro z hz
      simp [flushFrameJobs,flushFrameInputs,two] at hz
      rcases hz with rfl|rfl <;> assumption
  · refine ⟨by simp [flushFrameJobs,flushFrameInputs,zero,two,orderedJobs],?_,?_⟩
    · intro i
      by_cases h : i=0 <;> simp [flushFrameJobs,flushFrameInputs,zero,two,jobsAt,h]
    · intro z hz
      simpa [flushFrameJobs,flushFrameInputs,zero,two] using (show z=(0,f.first) from (by simpa [flushFrameJobs,flushFrameInputs,zero,two] using hz)) ▸ first

private theorem lemma92ProjectionFlushValues_dispatch_input_batch (p d : Nat) (xs : List Nat) (st : ProjectionWords) (length : st.1.length=d) :
    let jobs:=xs.map (fun x=>(0,x))
    let result:=xs.foldl (pushWords p d) st
    ∃ t,(dispatch p)^[t] ⟨st.1,st.2,jobs⟩=⟨result.1,result.2,[]⟩ := by
  induction xs generalizing st with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    let a:=pushWords p d st x
    have width : a.1.length=d := push_words_length p d st.1 st.2 x length
    let jobs:=xs.map (fun y=>(0,y))
    obtain ⟨t,first,_⟩:=dispatch_one p d st.1 [] st.2 x jobs length
    obtain ⟨u,tail⟩:=ih a width
    refine ⟨u+t,?_⟩
    rw [Function.iterate_add_apply]
    change (dispatch p)^[u] ((dispatch p)^[t] ⟨st.1,st.2,(0,x)::jobs⟩)=_
    have one : (dispatch p)^[t] ⟨st.1,st.2,(0,x)::jobs⟩=⟨a.1,a.2,jobs⟩ := by
      simpa only [List.nil_append,List.length_nil,Prod.mk.eta,a] using first
    rw [one]
    exact tail

theorem flush_frame_job_drain (p d : Nat) (st : ProjectionWords) (length : st.1.length=d) (f : ProjectionFrame) :
    let initial : ProjectionJobs ProjectionWords:=⟨st,flushFrameJobs f⟩
    let result:=(flushFrameInputs f).foldl (pushWords p d) st
    ∃ n,projectionJobRank d initial.pending ≤ n ∧
      projectionJobRun d (projectionFrameLane p) n initial=⟨result,[]⟩ := by
  intro initial result
  obtain ⟨t,done⟩:=lemma92ProjectionFlushValues_dispatch_input_batch p d (flushFrameInputs f) st length
  let extra:=projectionJobRank d initial.pending
  let final : ProjectionDispatch:=⟨result.1,result.2,[]⟩
  have idle (n : Nat) : (dispatch p)^[n] final=final := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply,show dispatch p final=final by rfl,ih]
  have eq:=projection_frame_job_run p d (extra+t) initial length
  have term : (dispatch p)^[t] (frameDispatchOf initial)=final := done
  rw [Function.iterate_add_apply,term,idle] at eq
  let z:=projectionJobRun d (projectionFrameLane p) (extra+t) initial
  have val : z.state=result := Prod.ext (congrArg ProjectionDispatch.frames eq) (congrArg ProjectionDispatch.out eq)
  have quiet : z.pending=[] := congrArg ProjectionDispatch.jobs eq
  refine ⟨extra+t,Nat.le_add_right ..,?_⟩
  change z=_
  cases h : z with
  | mk s jobs =>
    rw [h] at val quiet
    change s=result at val
    change jobs=[] at quiet
    rw [val,quiet]

theorem flush_frame_step (p d : Nat) (f : ProjectionFrame) (fs : List ProjectionFrame) (out : Nat×Nat) :
    flushWords p (d+1) (f::fs,out)=flushWords p d ((flushFrameInputs f).foldl (pushWords p d) (fs,out)) := by
  by_cases zero : f.count=0
  · simp [flushWords,flushFrameInputs,zero]
  by_cases two : f.count=2 <;> simp [flushWords,flushFrameInputs,zero,two]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushFrameLoad -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem flush_frame_load {P : Program} {w d q base jobs frames p entry : Nat}
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry) (f : ProjectionFrame)
    (args : ∀ j < 4,P[entry+j]?=flushLoadArgs[j]?.map Assignment.instr)
    (load : ∀ j < 16,P[entry+4+j]?=getFieldCode[j]?)
    (regs : JobLoopRegs c (d+1) q base jobs frames p) (row : PackedRoundAt c base frames q f)
    (fit : f.Fits p) (field : p ≤ 2^q) (wide : 4*q+2 ≤ w) (safe : 38 ≤ base)
    (cap : base+frames/w+1 < 2^w) :
    let z:=run P ω c 20
    z.pc=entry+20 ∧ (z.mem 7).toNat=packedFrameValue q f ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ r,11 ≤ r → z.mem r=c.mem r) ∧ z.written⊆c.written∪Finset.range 11 := by
  let a:=run P ω c 4
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω flushLoadArgs c (by rw [pc]; exact args)
  have atA : a.pc=entry+4 := loc.trans (congrArg (·+4) pc)
  change a.mem=regEval flushLoadArgs c.mem at mem
  have small : regCells flushLoadArgs⊆Finset.range 11 := by decide
  have keepA (r : Nat) (large : 11 ≤ r) : a.mem r=c.mem r := by
    rw [mem]
    exact regEval_preserves _ _ _ (fun h=> Nat.not_lt_of_ge large (Finset.mem_range.mp (small h)))
  have abi : (a.mem 1).toNat=frames ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=4*q+2 := by
    rw [mem]
    simpa [flushLoadArgs,regEval,Assignment.apply,RegOp.eval] using
      And.intro regs.framesAt (And.intro regs.word (And.intro regs.area regs.stride))
  obtain ⟨finish,inB,outB,coinB,bits,keepB,used⟩:=inline_packed_field_read load ω a atA (by omega) wide
    abi.1 abi.2.1 abi.2.2.1 abi.2.2.2 (by omega) cap
  have bound := packed_frame_value_fits f fit field
  have img : SlotsAt a.mem base frames (4*q+2) [packedFrameValue q f] := by
    refine ⟨?_,trivial⟩
    intro j hj
    unfold readBit
    rw [keepA _ (by exact (show 11 ≤ base by omega).trans (Nat.le_add_right ..))]
    exact row j hj
  have eqWord:=slot_read_exact [] img bound _ bits
  have val : ((run P ω a 16).mem 7).toNat=packedFrameValue q f := by
    rw [eqWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound.trans_le (Nat.pow_le_pow_right (by decide) wide))]
  have scratch : getFieldCells⊆Finset.range 11 := by decide
  have start : a.written⊆c.written∪Finset.range 11 := by
    change (run P ω c flushLoadArgs.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right small
  have runEq : run P ω c 20=run P ω a 16 := run_add P ω c 4 16
  dsimp only
  rw [runEq]
  refine ⟨finish,val,inB.trans ins,outB.trans outs,coinB.trans coins,?_,?_⟩
  · intro r lo
    exact (keepB r (fun h=> Nat.not_lt_of_ge lo (Finset.mem_range.mp (scratch h)))).trans (keepA r lo)
  · exact (used 16 le_rfl).trans (Finset.union_subset start (scratch.trans Finset.subset_union_right))

private theorem lemma92ProjectionFlushFrameLoad_flush_mask_payload {w q p : Nat} (raw shift : BitVec w) (f : ProjectionFrame)
    (data : raw.toNat=packedFrameValue q f) (shiftEq : shift.toNat=q)
    (fit : f.Fits p) (field : p ≤ 2^q) (ordinary : 0 < q) (wide : 4*q+2 ≤ w) :
    let one : BitVec w:=1
    let two:=one+one
    let tag:=raw%(two+two)
    (raw%(one <<< (tag*shift+two).toNat)).toNat=packedJobRecord q 0 (flushFrameJobs f) := by
  have wordLimit := Nat.lt_two_pow_self (n:=w)
  have count:=fit.count_le
  have occ := Nat.mul_le_mul_right q count
  let two:BitVec w:=1+1
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have t : two.toNat=2 := by
    dsimp only [two]
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  have four : (two+two).toNat=4 := by rw [BitVec.toNat_add,t,Nat.mod_eq_of_lt (by omega)]
  have dig : (raw%(two+two)).toNat=f.count := by
    rw [BitVec.toNat_umod,four,data]
    simp [packedFrameValue,frameDigits,Nat.add_mod,Nat.mod_eq_of_lt (show f.count < 4 by omega)]
  have width : ((raw%(two+two))*shift+two).toNat=f.count*q+2 := by
    rw [BitVec.toNat_add,BitVec.toNat_mul,dig,t,shiftEq,Nat.mod_eq_of_lt (show f.count*q < 2^w by omega),
      Nat.mod_eq_of_lt (by omega)]
  have expLess : f.count*q+2 < w := by omega
  have pow : ((1:BitVec w) <<< ((raw%(two+two))*shift+two).toNat).toNat=2^(2+f.count*q) := by
    rw [BitVec.toNat_shiftLeft,one,width,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) expLess),Nat.add_comm]
  change (raw%((1:BitVec w) <<< ((raw%(two+two))*shift+two).toNat)).toNat=_
  rw [BitVec.toNat_umod,pow,data,flush_frame_record f fit field]

set_option maxHeartbeats 800000 in
theorem flush_move_args {P : Program} {w d q base jobs frames p : Nat} (ω : Nat→BitVec w)
    (c : Config w) (f : ProjectionFrame) (site : ∀ j < 15,P[c.pc+j]?=flushMoveOps[j]?.map Assignment.instr)
    (regs : JobLoopRegs c (d+1) q base jobs frames p) (raw : (c.mem 7).toNat=packedFrameValue q f)
    (fit : f.Fits p) (field : p ≤ 2^q) (ordinary : 0 < q) (wide : 4*q+2 ≤ w)
    (frameEnd : frames+(4*q+2) < 2^w) :
    let z:=run P ω c 15
    z.pc=c.pc+15 ∧ (z.mem 1).toNat=jobs ∧ (z.mem 2).toNat=w ∧ (z.mem 3).toNat=base ∧
    (z.mem 4).toNat=4*q+2 ∧ (z.mem 15).toNat=packedJobRecord q 0 (flushFrameJobs f) ∧
    (z.mem 19).toNat=q ∧ (z.mem 17).toNat=d ∧ (z.mem 31).toNat=frames+(4*q+2) ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ z.written=c.written∪regCells flushMoveOps ∧
    ∀ r,r∉regCells flushMoveOps → z.mem r=c.mem r := by
  obtain ⟨pc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω flushMoveOps c site
  have payload:=lemma92ProjectionFlushFrameLoad_flush_mask_payload (c.mem 7) (c.mem 12) f raw regs.shift fit field ordinary wide
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have depth : (c.mem 17-1).toNat=d := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one,regs.depth]; omega),one,regs.depth]; omega
  have orig : (c.mem 31+c.mem 23).toNat=frames+(4*q+2) := by
    rw [BitVec.toNat_add,regs.framesAt,regs.stride,Nat.mod_eq_of_lt frameEnd]
  have keep (r : Nat) (away : r∉regCells flushMoveOps) : (run P ω c flushMoveOps.length).mem r=c.mem r := by
    rw [mem]; exact regEval_preserves _ _ _ away
  refine ⟨pc,?_,?_,?_,?_,?_,?_,?_,?_,ins,outs,coins,writes,keep⟩ <;>
    change ((run P ω c flushMoveOps.length).mem _).toNat=_ <;> rw [mem] <;>
    simp only [flushMoveOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update,ite_true,ite_false,dite_true,dite_false,Nat.reduceEqDiff,BitVec.or_self] <;>
    first | exact regs.originAt | exact regs.word | exact regs.area | exact regs.stride | exact payload |
      exact regs.shift | exact depth | exact orig

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushTransfer -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionFlushTransfer_migrate_root_row {w d q base jobs : Nat} {a b : Config w} (f : ProjectionFrame)
    (old : HeaderImage a base jobs (packedJobBankImage (d+1) q []))
    (mask : ∀ j,readBit b.mem base j=if jobs ≤ j ∧ j < jobs+(4*q+2)
      then (packedJobRecord q 0 (flushFrameJobs f)).testBit (j-jobs) else readBit a.mem base j) :
    HeaderImage b base jobs (packedJobBankImage d q (flushFrameJobs f)) := by
  apply (job_bank_image_iff b _).mpr
  intro i hi j hj
  rw [mask]
  cases i with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,Nat.add_sub_cancel_left]
    rw [if_pos (show jobs ≤ jobs+j ∧ jobs+j < jobs+(4*q+2) by omega)]
  | succ i =>
    have high : 4*q+2 ≤ (i+1)*(4*q+2) := by rw [Nat.succ_mul i (4*q+2)]; omega
    rw [if_neg (by omega),(job_bank_image_iff a _).mp old (i+1) (by omega) j hj]
    by_cases zero : f.count=0
    · simp [flushFrameJobs,flushFrameInputs,zero]
    by_cases two : f.count=2 <;> simp [flushFrameJobs,flushFrameInputs,zero,two,packedJobRecord,jobsAt]

theorem transfer_flush_frame_masked {P : Program} {w d q base jobs frames p entry : Nat}
    (site : FlushTransferAt P entry) (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (f : ProjectionFrame) (fs : List ProjectionFrame) (out : Nat×Nat)
    (old : ProjectionJobHeap c (d+1) q base jobs frames p ⟨(f::fs,out),[]⟩)
    (apart : ProjectionBanksApart (d+1) q frames jobs)
    (field : p ≤ 2^q) (ordinary : 0 < q) (wide : 4*q+2 ≤ w) (safe : 38 ≤ base)
    (frameEnd : frames+(4*q+2) < 2^w) (frameCap : base+frames/w+1 < 2^w)
    (jobCap : base+jobs/w+1 < 2^w) :
    let z:=run P ω c 62
    z.pc=entry+62 ∧ ProjectionJobHeap z d q base jobs (frames+(4*q+2)) p ⟨(fs,out),flushFrameJobs f⟩ ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame (d+1) q base jobs frames c z ∧
    z.written⊆c.written∪jobKernelCells w base jobs d q := by
  let a:=run P ω c 20
  have row : PackedRoundAt c base frames q f := by simpa using old.frameBank 0 f rfl
  have fit := old.fits f List.mem_cons_self
  obtain ⟨aPc,raw,inA,outA,coinA,keepA,usedA⟩:=flush_frame_load ω c pc f site.setup site.load old.regs
    row fit field wide safe frameCap
  change a.pc=entry+20 at aPc
  have transA (i : Nat) (h : 11 ≤ i) := congrArg BitVec.toNat (keepA i h)
  have regsA : JobLoopRegs a (d+1) q base jobs frames p :=
    ⟨(transA 12 (by decide)).trans old.regs.shift,(transA 17 (by decide)).trans old.regs.depth,
     (transA 21 (by decide)).trans old.regs.word,(transA 22 (by decide)).trans old.regs.area,
     (transA 23 (by decide)).trans old.regs.stride,(transA 30 (by decide)).trans old.regs.originAt,
     (transA 31 (by decide)).trans old.regs.framesAt,(transA 32 (by decide)).trans old.regs.modulus⟩
  obtain ⟨bPc,ix,word,area,stride,payload,shift,depth,orig,inB,outB,coinB,wrB,keepB⟩:=
    flush_move_args ω a f (by rw [aPc]; exact site.move) regsA raw fit field ordinary wide frameEnd
  let b:=run P ω a 15
  have atB : b.pc=entry+35 := bPc.trans (congrArg (·+15) aPc)
  obtain ⟨ePc,inE,outE,coinE,bits,keepE,usedE⟩:=inline_packed_field_store site.put ω b atB (by omega)
    wide ix word area stride (by omega) jobCap
  let e:=run P ω b 26
  have atE : e.pc=entry+61 := ePc
  let z:=e.assign 12 (e.mem 19)
  have runZ : run P ω c 62=z := by
    rw [show 62=(20+15+26)+1 by decide,run_succ,run_add P ω c (20+15) 26,run_add P ω c 20 15]
    change step P ω e=z
    rw [step,atE,site.restore]
    simp [z]
  have lowMove : regCells flushMoveOps⊆Finset.range 32 := by decide
  have clear (r : Nat) (lo : 16 ≤ r) (hi : r < base) : r∉putFieldCells base jobs w := by
    have big := Nat.le_add_right base (jobs/w)
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have numE (r : Nat) (lo : 16 ≤ r) (hi : r < base) := congrArg BitVec.toNat (keepE r (clear r lo hi))
  have numB (r : Nat) (h : r∉regCells flushMoveOps) := congrArg BitVec.toNat (keepB r h)
  have same (r : Nat) (h : r≠12) : z.mem r=e.mem r := Function.update_of_ne h _ _
  have high (r : Nat) (rlo : 16 ≤ r) (rhi : r < base) (nomove : r∉regCells flushMoveOps) :
      (z.mem r).toNat=(c.mem r).toNat :=
    (congrArg BitVec.toNat (same r (by omega))).trans ((numE r rlo rhi).trans ((numB r nomove).trans (transA r (by omega))))
  have qAt : (z.mem 12).toNat=q := by
    change (Function.update e.mem 12 (e.mem 19) 12).toNat=_
    rw [Function.update_self]
    exact (numE 19 (by decide) (by omega)).trans shift
  have regsZ : JobLoopRegs z d q base jobs (frames+(4*q+2)) p :=
    ⟨qAt,(congrArg BitVec.toNat (same 17 (by decide))).trans ((numE 17 (by decide) (by omega)).trans depth),
     (high 21 (by decide) (by omega) (by decide)).trans old.regs.word,
     (high 22 (by decide) (by omega) (by decide)).trans old.regs.area,
     (high 23 (by decide) (by omega) (by decide)).trans old.regs.stride,
     (high 30 (by decide) (by omega) (by decide)).trans old.regs.originAt,
     (congrArg BitVec.toNat (same 31 (by decide))).trans ((numE 31 (by decide) (by omega)).trans orig),
     (high 32 (by decide) (by omega) (by decide)).trans old.regs.modulus⟩
  have mask (j : Nat) : readBit z.mem base j=if jobs ≤ j ∧ j < jobs+(4*q+2)
      then (packedJobRecord q 0 (flushFrameJobs f)).testBit (j-jobs) else readBit c.mem base j := by
    have low := safe.trans (Nat.le_add_right base (j/w))
    have before : readBit z.mem base j=readBit e.mem base j := by unfold readBit; rw [same _ (by omega)]
    rw [before,bits]
    split
    · exact congrArg (fun n:Nat=> n.testBit (j-jobs)) payload
    · unfold readBit
      rw [keepB _ (fun h=> Nat.not_lt_of_ge (show 32 ≤ base+j/w by omega) (Finset.mem_range.mp (lowMove h))),
        keepA _ (by omega)]
  have previous : FrameBankAt z base frames q (f::fs) :=
    frame_bank_after_job old.frameBank old.length apart (Nat.zero_le _) (by
      intro j hj; simp only [Nat.zero_mul,Nat.add_zero] at hj; rw [mask,if_neg (by omega)])
  have smaller : FrameBankAt z base (frames+(4*q+2)) q fs := by
    intro i g found
    have atG:=previous (i+1) g (by simpa using found)
    simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using atG
  have len : (f::fs).length=d+1 := old.length
  have im : ProjectionJobHeap z d q base jobs (frames+(4*q+2)) p ⟨(fs,out),flushFrameJobs f⟩ :=
    ⟨regsZ,smaller,lemma92ProjectionFlushTransfer_migrate_root_row f old.jobBank mask,(high 36 (by decide) (by omega) (by decide)).trans old.first,
     (high 37 (by decide) (by omega) (by decide)).trans old.second,Nat.succ.inj len,
     fun g hg=> old.fits g (List.mem_cons_of_mem _ hg),flush_frame_invariant f fit _⟩
  have low : Finset.range 38⊆jobKernelCells w base jobs d q := Finset.subset_union_left
  have aFoot : a.written⊆c.written∪jobKernelCells w base jobs d q :=
    usedA.trans (Finset.union_subset_union_right ((Finset.range_mono (by decide : 11 ≤ 38)).trans low))
  have bFoot : b.written⊆c.written∪jobKernelCells w base jobs d q := by
    rw [show b.written=a.written∪regCells flushMoveOps from wrB]
    exact Finset.union_subset aFoot (lowMove.trans ((Finset.range_mono (by decide : 32 ≤ 38)).trans (low.trans Finset.subset_union_right)))
  have storeFoot : putFieldCells base jobs w⊆jobKernelCells w base jobs d q := by
    have h:=job_dispatch_cells (w:=w) (base:=base) (origin:=jobs) (q:=q) (Nat.zero_le d)
    simp only [Nat.zero_mul,Nat.add_zero] at h
    exact (Finset.subset_insert ..).trans (Finset.subset_union_right.trans h)
  have eFoot: e.written⊆c.written∪jobKernelCells w base jobs d q :=
    (usedE 26 le_rfl).trans (Finset.union_subset bFoot (storeFoot.trans Finset.subset_union_right))
  dsimp only
  rw [runZ]
  refine ⟨congrArg (·+1) atE,im,inE.trans (inB.trans inA),outE.trans (outB.trans outA),coinE.trans (coinB.trans coinA),?_,?_⟩
  · intro j hj _
    have away:=away_from_projection_slot (i:=0) (Nat.succ_pos (d+1)) hj
    simp only [Nat.zero_mul,Nat.add_zero] at away
    rw [mask,if_neg (by omega)]
  exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (low (by decide)),eFoot⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionFlushLoop_flush_depth_guard {P : Program} {w d q base jobs frames p entry done : Nat}
    (site : FlushProjectionAt P entry done) (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (s : ProjectionJobs ProjectionWords) (old : ProjectionJobHeap c d q base jobs frames p s)
    (hw : 0 < w) (signed : 2*d < 2^w) (safe : 38 ≤ base) :
    let z:=run P ω c 3
    z.pc=(if d=0 then done else entry+3) ∧ ProjectionJobHeap z d q base jobs frames p s ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧ z.written⊆c.written∪Finset.range 38 := by
  let a:=run P ω c 2
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω flushGuardOps c (by rw [pc]; exact site.test)
  have atA : a.pc=entry+2 := loc.trans (congrArg (·+2) pc)
  change a.mem=regEval flushGuardOps c.mem at mem
  have sign : (a.mem 10).msb=decide (d=0) := by
    have eq:=header_zero_test hw (c.mem 17) (by rw [old.regs.depth]; exact signed)
    rw [old.regs.depth] at eq
    rw [mem]
    simpa [regEval,Assignment.apply,RegOp.eval,flushGuardOps] using eq
  let z:Config w:={a with pc:=if d=0 then done else entry+3}
  have runZ : run P ω c 3=z := by
    rw [show 3=2+1 by decide,run_succ]
    change step P ω a=z
    rw [step,atA,site.branch]
    change (if (a.mem 10).msb then {a with pc:=done} else {a with pc:=entry+2+1})=z
    rw [sign]
    by_cases h : d=0 <;> simp [z,h]
  have high (r : Nat) (hi : 11 ≤ r) : z.mem r=c.mem r := by
    change a.mem r=_
    rw [mem]
    exact regEval_preserves _ _ _ (fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp ((by decide : regCells flushGuardOps⊆Finset.range 11) h)))
  have num (r : Nat) (hi : 11 ≤ r) := congrArg BitVec.toNat (high r hi)
  have bit (j : Nat) : readBit z.mem base j=readBit c.mem base j := by
    unfold readBit
    rw [high _ ((show 11 ≤ base by omega).trans (Nat.le_add_right ..))]
  have r:=old.regs
  have newRegs : JobLoopRegs z d q base jobs frames p :=
    ⟨(num 12 (by decide)).trans r.shift,(num 17 (by decide)).trans r.depth,
     (num 21 (by decide)).trans r.word,(num 22 (by decide)).trans r.area,
     (num 23 (by decide)).trans r.stride,(num 30 (by decide)).trans r.originAt,
     (num 31 (by decide)).trans r.framesAt,(num 32 (by decide)).trans r.modulus⟩
  dsimp only
  rw [runZ]
  refine ⟨rfl,⟨newRegs,fun i f k j h=>(bit _).trans (old.frameBank i f k j h),
    fun j h=>(bit _).trans (old.jobBank j h),(num 36 (by decide)).trans old.first,
    (num 37 (by decide)).trans old.second,old.length,old.fits,old.invariant⟩,ins,outs,coins,(fun j _ _=> bit j),?_⟩
  change (run P ω c flushGuardOps.length).written⊆_
  rw [writes]; exact Finset.union_subset_union_right (by decide)

private theorem lemma92ProjectionFlushLoop_suffix_kernel_cells {w base i j m n q : Nat} (start : i ≤ j)
    (stop : j+m*(4*q+2) ≤ i+n*(4*q+2)) : jobKernelCells w base j m q⊆jobKernelCells w base i n q := by
  intro x xmem
  rcases Finset.mem_union.mp xmem with low|bank
  · exact Finset.mem_union_left _ low
  · obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp bank
    exact Finset.mem_union_right _ (Finset.mem_Icc.mpr
      ⟨(Nat.add_le_add_left (Nat.div_le_div_right start) base).trans lo,
       hi.trans (Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right stop) base))⟩)

private theorem lemma92ProjectionFlushLoop_bank_frame_of_suffix {w d q base jobs frames : Nat} {c z : Config w}
    (h : ProjectionBankFrame d q base jobs (frames+(4*q+2)) c z) :
    ProjectionBankFrame (d+1) q base jobs frames c z := by
  intro j hj hf
  apply h j
  · rcases hj with a|a
    · exact Or.inl a
    · apply Or.inr
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ (d+1))) jobs).trans a
  · rcases hf with a|a
    · exact Or.inl (a.trans_le (Nat.le_add_right ..))
    · right
      rw [Nat.succ_mul] at a
      omega

theorem run_projection_flush_masked {P : Program} {w q base jobs p entry done : Nat}
    (site : FlushProjectionAt P entry done) (ω : Nat→BitVec w)
    (ordinary : 0 < q) (wide : 4*q+2 ≤ w) (safe : 38 ≤ base) (field : p ≤ 2^q) (mulFit : p*p ≤ 2^w)
    (d frames : Nat) (c : Config w) (pc : c.pc=entry) (st : ProjectionWords)
    (old : ProjectionJobHeap c d q base jobs frames p ⟨st,[]⟩)
    (apart : ProjectionBanksApart d q frames jobs) (countFit : 2*(d+1) < 2^w)
    (endJobs : jobs+d*(4*q+2) < 2^w) (jobCap : base+(jobs+d*(4*q+2))/w+1 < 2^w)
    (endFrames : frames+d*(4*q+2) < 2^w) (frameCap : base+(frames+d*(4*q+2))/w+1 < 2^w) :
    let region:=jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q
    ∃ t,let z:=run P ω c t
      z.pc=done ∧ ProjectionJobHeap z 0 q base jobs (frames+d*(4*q+2)) p ⟨([],flushWords p d st),[]⟩ ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧
      ∀ u ≤ t,(run P ω c u).written⊆c.written∪region := by
  induction d generalizing c st frames with
  | zero =>
    obtain ⟨fs,out⟩:=st
    have len : fs.length=0 := old.length
    obtain rfl : fs=[] := List.length_eq_zero_iff.mp len
    obtain ⟨zpc,heap,ins,outs,coins,bits,writes⟩:=lemma92ProjectionFlushLoop_flush_depth_guard site ω c pc ⟨([],out),[]⟩ old (by omega) (by omega) safe
    refine ⟨3,by simpa using zpc,by simpa only [Nat.zero_mul,Nat.add_zero,flushWords] using heap,
      ins,outs,coins,bits,?_⟩
    intro u hu
    exact (run_written_mono P ω c hu).trans (writes.trans (Finset.union_subset_union_right
      (Finset.subset_union_left.trans Finset.subset_union_left)))
  | succ d rec =>
    obtain ⟨_|⟨f,fs⟩,out⟩:=st
    · cases old.length
    let stride:=4*q+2
    let origin:=frames+stride
    let arena:=jobKernelCells w base jobs (d+1) q ∪ jobKernelCells w base frames (d+1) q
    let smaller:=jobKernelCells w base jobs d q ∪ jobKernelCells w base origin d q
    have len : fs.length=d := Nat.succ.inj old.length
    have fend : origin+d*stride=frames+(d+1)*stride := by dsimp [origin]; rw [Nat.succ_mul d]; omega
    have jl : jobs+d*stride ≤ jobs+(d+1)*stride := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ d)) _
    have fl : frames ≤ frames+(d+1)*stride := Nat.le_add_right .. 
    have guardOrigin : ProjectionBanksApart d q origin jobs := by
      change frames+(d+1)*stride ≤ jobs ∨ jobs+(d+1+1)*stride ≤ frames at apart
      change origin+d*stride ≤ jobs ∨ jobs+(d+1)*stride ≤ origin
      rcases apart with h|h
      · exact Or.inl (fend.trans_le h)
      · have down : jobs+(d+1)*stride ≤ jobs+(d+1+1)*stride := Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_succ (d+1))) jobs
        exact Or.inr (down.trans (h.trans (Nat.le_add_right ..)))
    have inside : smaller⊆arena := Finset.union_subset_union
      (lemma92ProjectionFlushLoop_suffix_kernel_cells le_rfl jl) (lemma92ProjectionFlushLoop_suffix_kernel_cells (Nat.le_add_right ..) fend.le)
    have nextJobs := jl.trans_lt endJobs
    have nextJobCap := (Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right jl) base)).trans_lt jobCap
    have nextFrames := fend.trans_lt endFrames
    have nextFrameCap : base+(origin+d*stride)/w+1 < 2^w := by rw [fend]; exact frameCap
    let a:=run P ω c 3
    obtain ⟨aPc,imgA,inA,outA,coinA,maskA,wrA⟩:=lemma92ProjectionFlushLoop_flush_depth_guard site ω c pc ⟨(f::fs,out),[]⟩ old (by omega) (by omega) safe
    have locA : a.pc=entry+3 := by simpa using aPc
    have job0 : jobs ≤ jobs+(d+1)*stride := Nat.le_add_right ..
    have frm0 : origin ≤ frames+(d+1)*stride := (Nat.le_add_right origin (d*stride)).trans_eq fend
    obtain ⟨bPc,imgB,inB,outB,coinB,maskB,wrB⟩:=transfer_flush_frame_masked site.transfer ω a locA f fs out imgA apart
      field ordinary wide safe (frm0.trans_lt endFrames)
      ((Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right fl) base)).trans_lt frameCap)
      ((Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right job0) base)).trans_lt jobCap)
    let b:=run P ω a 62
    obtain ⟨fuel,rank,next⟩:=flush_frame_job_drain p d (fs,out) len f
    have interior:=interior_job_heap_bits site.head site.frame site.tail ω guardOrigin (by omega) wide safe
      field mulFit (by omega) nextJobs nextJobCap nextFrames nextFrameCap
    obtain ⟨s,xPc,imgX,inX,outX,coinX,maskX,wrX⟩:=run_projection_job_loop_bits site.head ω smaller interior
      Finset.subset_union_left guardOrigin (by omega) wide safe field (by omega) nextJobs nextJobCap fuel b bPc _ imgB rank
    rw [next] at imgX
    let x:=run P ω b s
    obtain ⟨t,atEnd,last,ins,outs,coins,maskFinal,written⟩:=rec origin x xPc _ imgX guardOrigin (by omega) nextJobs nextJobCap nextFrames nextFrameCap
    let n:=65+s+t
    have eq : run P ω c n=run P ω x t := by
      dsimp only [n,x,b,a]
      rw [run_add P ω c (65+s) t,run_add P ω c 65 s,show 65=3+62 by decide,run_add P ω c 3 62]
    have aUsed : a.written⊆c.written∪arena := wrA.trans (Finset.union_subset_union_right
      (Finset.subset_union_left.trans Finset.subset_union_left))
    have bUsed : b.written⊆c.written∪arena := wrB.trans (Finset.union_subset aUsed
      ((Finset.subset_union_left.trans inside).trans Finset.subset_union_right))
    have xUsed : x.written⊆c.written∪arena := (wrX s le_rfl).trans (Finset.union_subset bUsed
      (inside.trans Finset.subset_union_right))
    have allUsed := (written t le_rfl).trans (Finset.union_subset xUsed (inside.trans Finset.subset_union_right))
    refine ⟨n,?_⟩
    dsimp only
    rw [eq]
    refine ⟨atEnd,?_,ins.trans (inX.trans (inB.trans inA)),outs.trans (outX.trans (outB.trans outA)),
      coins.trans (coinX.trans (coinB.trans coinA)),
      (maskA.trans maskB).trans (lemma92ProjectionFlushLoop_bank_frame_of_suffix (maskX.trans maskFinal)),fun u hu=>(run_written_mono P ω c hu).trans (eq ▸ allUsed)⟩
    rw [flush_frame_step]
    change ProjectionJobHeap _ 0 q base jobs (frames+(d+1)*stride) p _
    rw [←fend]
    exact last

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

/- Stage.ParentHashWord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

private theorem lemma92ParentHashWord_unsigned_nat_bits (q n : ℕ) :
    (BitVec.ofBoolListBE (natBits q n)).toNat=n%2^q := by
  have same : natBits q n=natBits q (n%2^q) := by
    unfold natBits
    apply List.map_congr_left
    intro j hj
    have low : j< q := List.mem_range.mp (List.mem_reverse.mp hj)
    simp [Nat.testBit_mod_two_pow,low]
  rw [same]
  exact decode_reversed_test_bits (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem flushed_hash_word {Q : Program} {w b : ℕ} (ω : ℕ→BitVec w) (c : Config w)
    (xs : List Bool) (hb : 4≤ b) (fit : b≤ w) (u v : ℕ)
    (value : natBits (hashQ b) u++natBits (hashQ b) v++List.replicate (b-2*hashQ b) false=xs)
    (site : ∀ j<7,Q[c.pc+j]?=pairHashEndOps[j]?.map Assignment.instr)
    (first : (c.mem 7).toNat=u) (second : (c.mem 8).toNat=v)
    (width : (c.mem 4).toNat=hashQ b) (pad : (c.mem 5).toNat=b-2*hashQ b) :
    let d := run Q ω c 7
    d.pc=c.pc+7 ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE xs).toNat ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({10,11,14,16,41}:Finset ℕ),d.mem j=c.mem j) ∧ d.written=c.written∪{10,11,14,16,41} := by
  let q := hashQ b
  let E := 2^q
  let r := b-2*q
  let lo := u%E
  let hi := v%E
  let pair := lo*E+hi
  have spec : (BitVec.ofBoolListBE xs).toNat=pair*2^r := by
    rw [←value,label_append_value,label_append_value,label_zero_suffix,List.length_replicate,
      lemma92ParentHashWord_unsigned_nat_bits,lemma92ParentHashWord_unsigned_nat_bits]
    simp [natBits,q,r,pair,E,lo,hi]
  have field : q< w := by dsimp [q,hashQ]; omega
  have eFit : E<2^w := Nat.pow_lt_pow_right (by decide) field
  have full : xs.length=b := by rw [←value]; simp [natBits,hashQ]; omega
  have bound : pair*2^r<2^w := by
    rw [←spec]
    exact (BitVec.ofBoolListBE xs).isLt.trans_le (Nat.pow_le_pow_right (by decide) (full.trans_le fit))
  have pairLe : pair≤ pair*2^r := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have lowLe : lo*E≤ pair := Nat.le_add_right .. 
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have pow : ((1:BitVec w) <<< (c.mem 4).toNat).toNat=E := by
    rw [BitVec.toNat_shiftLeft,one,width,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt eFit]
  let ew := (1:BitVec w) <<< (c.mem 4).toNat
  let a := (c.mem 7%ew) <<< (c.mem 4).toNat
  let vword := a+(c.mem 8%ew)
  have av : a.toNat=lo*E := by
    change ((c.mem 7%ew) <<< (c.mem 4).toNat).toNat=_
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_umod,show ew.toNat=E from pow,first,width,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (show lo*E<2^w by omega)
  have pv : vword.toNat=pair := by
    change (a+(c.mem 8%ew)).toNat=_
    rw [BitVec.toNat_add,av,BitVec.toNat_umod,show ew.toNat=E from pow,second]
    exact Nat.mod_eq_of_lt (show pair<2^w by omega)
  have finalVal : (vword <<< (c.mem 5).toNat).toNat=(BitVec.ofBoolListBE xs).toNat := by
    rw [BitVec.toNat_shiftLeft,pv,pad,spec,Nat.shiftLeft_eq,Nat.mod_eq_of_lt bound]
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω pairHashEndOps c site
  let d := run Q ω c 7
  change d.mem=regEval pairHashEndOps c.mem at mem
  refine ⟨pc,?_,inp,out,coin,?_,?_⟩
  · change (d.mem 41).toNat=_
    rw [mem]
    simpa [pairHashEndOps,regEval,Assignment.apply,RegOp.eval,vword,a,ew] using finalVal
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [pairHashEndOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · apply writes.trans
    apply congrArg (c.written ∪ ·)
    decide

end ExactPatternStream.HashProof
end

/- Stage.HashReaderExecutable -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem parser_word_fold {Q : Type} (w : ℕ) (emit : Q→ℕ→Q) (x : List Bool) (st : BitBuffer w×Q) :
    lemma92HashReaderExecutable_parserImage (x.foldl (blockStep w (fun q ys => emit q (bitsVal ys))) st) =
      x.foldl (parserWordStep w emit) (lemma92HashReaderExecutable_parserImage st) := by
  induction x generalizing st with
  | nil => rfl
  | cons a x ih =>
    rcases st with ⟨buf,q⟩
    simp only [List.foldl_cons,ih]
    rw [show lemma92HashReaderExecutable_parserImage (blockStep w (fun s ys => emit s (bitsVal ys)) (buf,q) a) =
        parserWordStep w emit (lemma92HashReaderExecutable_parserImage (buf,q)) a from parser_word_step w emit buf q a]

theorem bit_hash_words_correct (L b : ℕ) (s : HSeed L b) (x : List Bool) (hx : x.length=L) :
    bitHashWords L b (hashPrime b) ((List.ofFn s).map (fun z => (z.1.val,z.2.val))) x=hashEval L b s x := by
  by_cases hL : L≤ b
  · simp [bitHashWords,hashEval,hL]
  by_cases hs : b≤3
  · simp [bitHashWords,hashEval,hL,hs]
  let p:=hashPrime b
  let seed:=List.ofFn s
  let ns:=seed.map (fun z => (z.1.val,z.2.val))
  let w:=hashQ b-1
  let emit := fun (st : ProjectionWords) (z : ℕ) => pushWords p seed.length st (z%p)
  let field := fun (st : ProjectionWords) (z : ZMod p) => pushWords p seed.length st z.val
  let pad:=List.replicate (hashBlocks L b*w-L) false
  let init:=(emptyBuf w,initWords ns)
  have caststep : (fun (q : ProjectionWords) (ys : List Bool) => field q (bitsVal ys)) =
      (fun q ys => emit q (bitsVal ys)) := by
    funext q ys
    simp [field,emit,ZMod.val_natCast]
  have parsed : (pad.foldl (parserWordStep w emit) (x.foldl (parserWordStep w emit) (lemma92HashReaderExecutable_parserImage init))).2=
      (hashPhi L b x).foldl field (initWords ns) := by
    rw [←List.foldl_append,←parser_word_fold]
    rw [←caststep,List.foldl_append]
    exact congrArg (fun st => (lemma92HashReaderExecutable_parserImage st).2) (phi_fold (by omega) x hx field (initWords ns))
  have hd := at_least_three_blocks (Nat.lt_of_not_ge hL) (show 4≤ b by omega)
  have sz : (applyRounds seed (hashPhi L b x)).length=2 := by
    rw [rounds_len,List.length_ofFn]
    simpa [hashRounds,hL,hs,hashPhi] using rounds_reach (hashBlocks L b) (by omega)
  obtain ⟨u,v,hpair⟩:=List.length_eq_two.mp sz
  have ff : flushWords p seed.length ((hashPhi L b x).foldl field (initWords ns))=(u.val,v.val) := by
    have h := projection_words_correct seed (hashPhi L b x)
    rw [hpair] at h
    simp [projectionWords,field,p,ns,List.foldl_map] at h
    exact h.trans (by rfl)
  simp only [bitHashWords,hashEval,if_neg hL,if_neg hs,List.length_map]
  change natBits (hashQ b) (flushWords p seed.length
    (pad.foldl (parserWordStep w emit) (x.foldl (parserWordStep w emit) (lemma92HashReaderExecutable_parserImage init))).2).1 ++
    natBits (hashQ b) (flushWords p seed.length
    (pad.foldl (parserWordStep w emit) (x.foldl (parserWordStep w emit) (lemma92HashReaderExecutable_parserImage init))).2).2 ++ _ = hashPsi b (applyRounds seed (hashPhi L b x))
  rw [parsed,ff,hpair]
  simp [hashPsi]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionHeapHashEnd -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

private theorem lemma92ProjectionHeapHashEnd_heap_hash_end_args {P : Program} {w b d base jobs frames p : Nat}
    {s : ProjectionJobs ProjectionWords} (ω : Nat→BitVec w) (c : Config w)
    (site : HeapHashEndAt P c.pc) (im : ProjectionJobHeap c d (hashQ b) base jobs frames p s)
    (hashWidth : (c.mem 45).toNat=b) :
    let z:=run P ω c 5
    z.pc=c.pc+5 ∧ (z.mem 7).toNat=s.state.2.1 ∧ (z.mem 8).toNat=s.state.2.2 ∧
    (z.mem 4).toNat=hashQ b ∧ (z.mem 5).toNat=b-2*hashQ b ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j,j∉({4,5,7,8}:Finset Nat) → z.mem j=c.mem j) ∧ z.written=c.written∪{4,5,7,8} := by
  have small : 2*hashQ b ≤ b := by simp [hashQ]; omega
  have lim : b < 2^w := hashWidth ▸ (c.mem 45).isLt
  have width := im.regs.shift
  have twice : (c.mem 12+c.mem 12).toNat=2*hashQ b := by
    rw [BitVec.toNat_add,width,Nat.mod_eq_of_lt (by omega)]; omega
  have pad : (c.mem 45-(c.mem 12+c.mem 12)).toNat=b-2*hashQ b := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,twice,hashWidth]; exact small),hashWidth,twice]
  obtain ⟨pc,mem,ins,outs,coins,writes⟩ := reg_circuit P ω heapHashEndArgs c site.args
  let z:=run P ω c 5
  change z.mem=regEval heapHashEndArgs c.mem at mem
  refine ⟨pc,?_,?_,?_,?_,ins,outs,coins,?_,?_⟩
  · change (z.mem 7).toNat=_
    rw [mem]; simpa [heapHashEndArgs,regEval,Assignment.apply,RegOp.eval] using im.first
  · change (z.mem 8).toNat=_
    rw [mem]; simpa [heapHashEndArgs,regEval,Assignment.apply,RegOp.eval] using im.second
  · change (z.mem 4).toNat=_
    rw [mem]; simpa [heapHashEndArgs,regEval,Assignment.apply,RegOp.eval] using width
  · change (z.mem 5).toNat=_
    rw [mem]; simpa [heapHashEndArgs,regEval,Assignment.apply,RegOp.eval] using pad
  · intro j hj
    change z.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [heapHashEndArgs,regEval,Assignment.apply,Function.update_of_ne,hj]
  · exact writes.trans (congrArg (c.written ∪ ·) (by decide))

theorem publish_projection_heap {P : Program} {w b d base jobs frames p : Nat}
    {s : ProjectionJobs ProjectionWords} (ω : Nat→BitVec w) (c : Config w)
    (site : HeapHashEndAt P c.pc) (im : ProjectionJobHeap c d (hashQ b) base jobs frames p s)
    (hashWidth : (c.mem 45).toNat=b) (ordinary : 4 ≤ b) (fit : b ≤ w) :
    let xs:=natBits (hashQ b) s.state.2.1++natBits (hashQ b) s.state.2.2++List.replicate (b-2*hashQ b) false
    let z:=run P ω c 12
    z.pc=c.pc+12 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE xs).toNat ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j,j∉({4,5,7,8,10,11,14,16,41}:Finset Nat) → z.mem j=c.mem j) ∧
    z.written=c.written∪{4,5,7,8,10,11,14,16,41} := by
  let a:=run P ω c 5
  obtain ⟨pc,first,second,width,pad,ins,outs,coins,keep,writes⟩:=lemma92ProjectionHeapHashEnd_heap_hash_end_args ω c site im hashWidth
  change a.pc=c.pc+5 at pc
  have suffix (j : Nat) (hj : j < 7) : P[a.pc+j]?=pairHashEndOps[j]?.map Assignment.instr := by
    rw [pc]; exact site.finish j hj
  obtain ⟨done,value,ins',outs',coins',keep',writes'⟩:=flushed_hash_word ω a _ ordinary fit _ _ rfl suffix first second width pad
  dsimp only
  rw [show 12=5+7 by decide,run_add]
  refine ⟨by rw [done,pc],value,ins'.trans ins,outs'.trans outs,coins'.trans coins,?_,?_⟩
  · intro j hj
    apply (keep' j ?_).trans (keep j ?_)
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at *; tauto
  · rw [writes',writes,Finset.union_assoc]
    congr 1

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushPublish -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem parsed_hash_value {L b : Nat} (seed : HSeed L b) (key : List Bool) (length : key.length=L)
    (long : b < L) (ordinary : 4 ≤ b) :
    let seeds:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
    let pair:=flushWords (hashPrime b) seeds.length (parsedHashState L b (hashPrime b) seeds key)
    natBits (hashQ b) pair.1++natBits (hashQ b) pair.2++List.replicate (b-2*hashQ b) false=hashEval L b seed key := by
  simpa only [bitHashWords,if_neg (show ¬L ≤ b by omega),if_neg (show ¬b ≤ 3 by omega),
    parsedHashState,List.foldl_append] using bit_hash_words_correct L b seed key length

private theorem lemma92ProjectionFlushPublish_flush_arena_register {w q base jobs frames d : Nat} (safe : 46 ≤ base) :
    45∉jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q := by
  have away (offset : Nat) : 45∉jobKernelCells w base offset d q := by
    change 45∉Finset.range 38∪Finset.Icc _ _
    rw [Finset.mem_union,not_or]
    exact ⟨by decide,fun h=> Nat.not_le_of_lt (show 45 < base+offset/w from
      (show 45 < base by omega).trans_le (Nat.le_add_right ..)) (Finset.mem_Icc.mp h).1⟩
  exact fun h=>(Finset.mem_union.mp h).elim (away _) (away _)

theorem flush_projection_hash_to_parent_masked {P : Program} {w L b base jobs frames entry publish : Nat}
    (flush : FlushProjectionAt P entry publish) (finish : HeapHashEndAt P publish)
    (seed : HSeed L b) (key : List Bool) (length : key.length=L) (long : b < L)
    (ordinary : 4 ≤ b) (fit : b ≤ w) (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (hashWidth : (c.mem 45).toNat=b) :
    let q:=hashQ b
    let p:=hashPrime b
    let seeds:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
    let d:=seeds.length
    let region:=jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q
    ProjectionJobHeap c d q base jobs frames p ⟨parsedHashState L b p seeds key,[]⟩ →
    4*q+2 ≤ w → 46 ≤ base → p ≤ 2^q → p*p ≤ 2^w → ProjectionBanksApart d q frames jobs →
    2*(d+1) < 2^w → jobs+d*(4*q+2) < 2^w → base+(jobs+d*(4*q+2))/w+1 < 2^w →
    frames+d*(4*q+2) < 2^w → base+(frames+d*(4*q+2))/w+1 < 2^w →
    ∃ t,let z:=run P ω c t
      z.pc=publish+12 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed key)).toNat ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧
      ∀ u ≤ t,(run P ω c u).written⊆c.written∪insert 41 region ∧
        (∀ j∉insert 41 region,(run P ω c u).mem j=c.mem j) ∧
        spaceBits w (run P ω c u)≤ spaceBits w c+2*(d*(4*q+2))+83*w := by
  intro q p seeds d region img wide safe pFit mulFit apart countFit endJobs jobCap endFrames frameCap
  let clean:Config w:={c with written:=∅}
  have reset : withPriorWrites c.written clean=c := by simp [withPriorWrites,clean]
  have replay (u : Nat) : run P ω c u=withPriorWrites c.written (run P ω clean u) := by
    conv_lhs => rw [←reset]
    exact run_prior P ω _ _ _
  have qpos : 0 < q := by dsimp [q,hashQ]; omega
  let input:=parsedHashState L b p seeds key
  have image : ProjectionJobHeap clean d q base jobs frames p ⟨input,[]⟩ :=
    ⟨⟨img.regs.shift,img.regs.depth,img.regs.word,img.regs.area,img.regs.stride,img.regs.originAt,
      img.regs.framesAt,img.regs.modulus⟩,img.frameBank,img.jobBank,img.first,img.second,img.length,img.fits,img.invariant⟩
  obtain ⟨n,loc,drained,ins,outs,coins,mask,touched⟩:=run_projection_flush_masked flush ω qpos wide (by omega)
    pFit mulFit d frames clean pc input image apart countFit endJobs jobCap endFrames frameCap
  let a:=run P ω clean n
  have low : a.written⊆region := by simpa only [clean,Finset.empty_union] using touched n le_rfl
  have width : (a.mem 45).toNat=b :=
    (congrArg BitVec.toNat (run_mem_of_unwritten P ω clean n 45 (fun h=> lemma92ProjectionFlushPublish_flush_arena_register safe (low h)))).trans hashWidth
  have fin : HeapHashEndAt P a.pc := loc ▸ finish
  obtain ⟨atEnd,digest,ins',outs',coins',keep,wr⟩:=publish_projection_heap ω a fin drained width ordinary fit
  let v:=run P ω a 12
  have value : (v.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed key)).toNat :=
    digest.trans (congrArg (fun bs:List Bool=>(BitVec.ofBoolListBE bs).toNat) (parsed_hash_value seed key length long ordinary))
  let cells : Finset Nat:={4,5,7,8,10,11,14,16,41}
  have small : cells⊆insert 41 region := by
    have subset : cells⊆insert 41 (Finset.range 38) := by decide
    exact subset.trans (Finset.insert_subset_insert _ (Finset.subset_union_left.trans Finset.subset_union_left))
  have all : v.written⊆insert 41 region := by
    rw [show v.written=a.written∪cells from wr]
    exact Finset.union_subset (low.trans (Finset.subset_insert ..)) small
  have eq : run P ω clean (n+12)=v := run_add P ω clean n 12
  refine ⟨n+12,?_⟩
  dsimp only
  rw [replay (n+12),eq]
  refine ⟨atEnd.trans (congrArg (·+12) loc),value,ins'.trans ins,outs'.trans outs,coins'.trans coins,?_,?_⟩
  · intro j hj hf
    apply Eq.trans _ (mask j hj hf)
    change readBit (run P ω a 12).mem base j=readBit a.mem base j
    unfold readBit
    rw [keep]
    have high:=safe.trans (Nat.le_add_right base (j/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  intro u hu
  have own : (run P ω clean u).written⊆insert 41 region := (run_written_mono P ω clean hu).trans (eq ▸ all)
  have frame : (run P ω c u).written⊆c.written∪insert 41 region := by
    rw [replay]
    exact Finset.union_subset (own.trans Finset.subset_union_right) Finset.subset_union_left
  refine ⟨frame,?_,?_⟩
  · intro j hj
    rw [replay]
    exact run_mem_of_unwritten P ω clean u j (fun h=> hj (own h))
  · have hcard : (run P ω c u).written.card ≤ c.written.card+(region.card+1) :=
      (Finset.card_le_card frame).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_insert_le ..) _))
    have hj:=job_kernel_bits (w:=w) (base:=base) (origin:=jobs) (d:=d) (q:=q) (by omega)
    have hf:=job_kernel_bits (w:=w) (base:=base) (origin:=frames) (d:=d) (q:=q) (by omega)
    have hr:=Nat.mul_le_mul_right w (Finset.card_union_le (jobKernelCells w base jobs d q) (jobKernelCells w base frames d q))
    change region.card*w≤ _ at hr
    rw [Nat.add_mul] at hr
    have hc:=Nat.mul_le_mul_right w hcard
    simp only [Nat.add_mul,Nat.one_mul] at hc
    unfold spaceBits
    rw [Nat.mul_comm w (run P ω c u).written.card,Nat.mul_comm w c.written.card]
    omega

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPadding -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_parser_remainder (b d : ℕ) (bits : List Bool) (s : ProjectionParserWords)
    (valid : s.1.1 < hashQ b-1) :
    ((bits.foldl (projectionParserStep b d) s).1.1)=(s.1.1+bits.length)%(hashQ b-1) := by
  let r:=hashQ b-1
  have hr : 0 < r := (Nat.zero_le s.1.1).trans_lt valid
  induction bits generalizing s with
  | nil => simpa only [List.foldl_nil,List.length_nil,Nat.add_zero] using (Nat.mod_eq_of_lt valid).symm
  | cons a xs ih =>
    let next:=projectionParserStep b d s a
    have count : next.1.1=(s.1.1+1)%r := by
      by_cases lo : s.1.1+1 < r
      · dsimp only [next,projectionParserStep,parserWordStep]
        change (if s.1.1+1 < r then _ else _ : ProjectionParserWords).1.1=_
        rw [if_pos lo,Nat.mod_eq_of_lt lo]
      · have full : s.1.1+1=r := Nat.le_antisymm valid (Nat.le_of_not_gt lo)
        dsimp only [next,projectionParserStep,parserWordStep]
        change (if s.1.1+1 < r then _ else _ : ProjectionParserWords).1.1=_
        rw [if_neg lo,full,Nat.mod_self]
    have good : next.1.1 < r := count.trans_lt (Nat.mod_lt _ hr)
    change (xs.foldl _ next).1.1=_
    rw [ih next good,count,Nat.mod_add_mod]
    congr 1
    simp only [List.length_cons]; omega

theorem projection_pad_length (L b : ℕ) (ordinary : 4 ≤ b) :
    let r:=hashQ b-1
    (r-L%r)%r=hashBlocks L b*r-L := by
  intro r
  have pos : 0 < r := by dsimp [r,hashQ]; omega
  change (r-L%r)%r=(L+r-1)/r*r-L
  let t:=L%r
  let n:=L/r
  have lt : t < r := Nat.mod_lt _ pos
  have decomp : t+n*r=L := Nat.mod_add_div' L r
  by_cases zero : t=0
  · have shape : L+r-1=(r-1)+n*r := by omega
    have div := Nat.add_mul_div_right (r-1) n pos
    rw [Nat.div_eq_of_lt (by omega : r-1 < r),Nat.zero_add] at div
    change (r-t)%r=_
    rw [shape,div,zero,Nat.sub_zero,Nat.mod_self]
    omega
  · have shape : L+r-1=(t-1)+(n+1)*r := by rw [Nat.succ_mul]; omega
    have div:=Nat.add_mul_div_right (t-1) (n+1) pos
    rw [Nat.div_eq_of_lt (by omega : t-1 < r),Nat.zero_add] at div
    change (r-t)%r=_
    rw [shape,div,Nat.succ_mul,Nat.mod_eq_of_lt (by omega : r-t < r)]
    omega

theorem run_projection_padding_masked {Q : Program} {w d b base jobs frames entry done : ℕ}
    (site : ProjectionPadAt Q entry done) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (limits : ProjectionLimits w d b base jobs frames) (safe : 58 ≤ base) (key : List Bool) (initial : ProjectionWords)
    (stored : ProjectionParserAt c d b base jobs frames
      (key.foldl (projectionParserStep b d) ((0,0),initial))) :
    let r:=hashQ b-1
    let pad:=List.replicate (hashBlocks key.length b*r-key.length) false
    let next:=pad.foldl (projectionParserStep b d) (key.foldl (projectionParserStep b d) ((0,0),initial))
    let region:=insert 56 (projectionWordCells∪projectionParserCells w base jobs frames d (hashQ b))
    ∃ t, let z:=run Q ω c t
      z.pc=done ∧ ProjectionParserAt z d b base jobs frames next ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ProjectionBankFrame d (hashQ b) base jobs frames c z ∧ (∀ j ∉ region,z.mem j=c.mem j) ∧ ∀ u ≤ t,(run Q ω c u).written ⊆ c.written∪region := by
  intro r pad next region
  let st:=key.foldl (projectionParserStep b d) ((0,0),initial)
  let q:=hashQ b
  let a:=run Q ω c 5
  have ordinary:=limits.ordinary
  have rpos : 0 < r := by dsimp [r,hashQ]; omega
  have size : pad.length=(r-key.length%r)%r := by
    rw [projection_pad_length key.length b ordinary]; simp [pad,r]
  have count : (c.mem 50).toNat=key.length%r :=
    stored.count.trans (by simpa only [Nat.zero_add] using projection_parser_remainder b d key ((0,0),initial) rpos)
  have qv := stored.heap.regs.shift
  have enough : 0 < w := by have := limits.wide; omega
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one enough
  have width : (c.mem 12-1).toNat=r := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,qv,one]; omega),qv,one]
  have delta : ((c.mem 12-1)-c.mem 50).toNat=r-key.length%r := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,width,count]; exact (Nat.mod_lt _ rpos).le),width,count]
  obtain ⟨loc,mem,ins,outs,coin,writes⟩:=reg_circuit Q ω projectionPadOps c (by rw [pc]; exact site.setup)
  change a.mem=regEval projectionPadOps c.mem at mem
  have vals : a.mem 56=0 ∧ (a.mem 57).toNat=pad.length := by
    rw [mem]
    simp only [projectionPadOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update,dite_true,dite_false,Nat.reduceEqDiff,BitVec.sub_self,BitVec.toNat_umod,delta,width,size,and_true]
    rfl
  have cellBound : regCells projectionPadOps ⊆ insert 56 projectionWordCells := by decide
  have keep (j : ℕ) (away : j ∉ insert 56 projectionWordCells) : a.mem j=c.mem j := by
    rw [mem]; exact regEval_preserves _ _ _ (fun h=> away (cellBound h))
  have setupFrame : ProjectionBankFrame d (hashQ b) base jobs frames c a := fun j _ _=> by
        unfold readBit; rw [keep]
        have high:=safe.trans (Nat.le_add_right base (j/w))
        simp only [projectionWordCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have image : ProjectionParserAt a d b base jobs frames st := by
    refine ⟨stored.heap.of_saved ?_ ?_,(congrArg BitVec.toNat (keep 50 (by decide))).trans stored.count,
      (congrArg BitVec.toNat (keep 51 (by decide))).trans stored.value,stored.countBound,stored.valueBound⟩
    · intro j lo _; apply keep
      simp only [projectionWordCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
    · intro j; unfold readBit; rw [keep]
      have high:=safe.trans (Nat.le_add_right base (j/w))
      simp only [projectionWordCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have zeroBits (j : ℕ) (hj : j < pad.length) :
      ((((0:BitVec w) >>> (pad.length-1-j)) &&& 1).toNat)=(pad.getD j false).toNat := by
    have h : j < hashBlocks key.length b*r-key.length := by simpa [pad] using hj
    simp [pad,List.getD_eq_getElem?_getD,List.getElem?_replicate,h]
  have fit : pad.length ≤ w := by
    have:=limits.wide
    have rem := Nat.mod_lt (r-key.length%r) rpos
    dsimp only [r] at *
    omega
  obtain ⟨t,doneAt,finalState,_,_,inD,outD,coinD,wordFrame,frame,used⟩:=run_projection_word_masked site.loop ω limits safe pad 0
    zeroBits fit a (loc.trans (congrArg (·+5) pc)) st image vals.1 vals.2
  have opIn : insert 56 projectionWordCells ⊆ region :=
    Finset.insert_subset_insert _ Finset.subset_union_left
  have aUse := writes.le.trans (Finset.union_subset_union_right (cellBound.trans opIn))
  have charge := (used t le_rfl).trans (Finset.union_subset aUse ((Finset.subset_insert ..).trans Finset.subset_union_right))
  refine ⟨5+t,?_⟩
  dsimp only
  rw [run_add]
  exact ⟨doneAt,finalState,inD.trans ins,outD.trans outs,coinD.trans coin,setupFrame.trans wordFrame,
    fun j hj=>(frame j (fun h=> hj (Finset.mem_insert_of_mem h))).trans (keep j (fun h=> hj (opIn h))),
    fun u hu=>(run_written_mono Q ω c hu).trans (by rw [run_add]; exact charge)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParsedHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem run_parsed_hash_to_parent_masked {P : Program} {w L b base jobs frames entry : Nat}
    (site : ProjectionHashReturnAt P entry) (seed : HSeed L b) (key : List Bool)
    (len : key.length=L) (long : b < L) (fit : b ≤ w) (safe : 58 ≤ base)
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry) (width : (c.mem 45).toNat=b) :
    let q:=hashQ b
    let seeds:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
    let d:=seeds.length
    let range:=insert 41 (insert 56 (projectionWordCells∪projectionParserCells w base jobs frames d q))
    ProjectionLimits w d b base jobs frames →
    ProjectionParserAt c d b base jobs frames (key.foldl (projectionParserStep b d) ((0,0),initWords seeds)) →
    ∃ t,let z:=run P ω c t
      z.pc=entry+707 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed key)).toNat ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d q base jobs frames c z ∧ (∀ j∉range,z.mem j=c.mem j) ∧
      ∀ u ≤ t,(run P ω c u).written⊆c.written∪range := by
  intro q seeds d range lim heap
  let parser:=insert 56 (projectionWordCells∪projectionParserCells w base jobs frames d q)
  let banks:=jobKernelCells w base jobs d q∪jobKernelCells w base frames d q
  have bankSub : banks⊆parser := Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_insert ..))
  have finSub : insert 41 banks⊆range := Finset.insert_subset_insert 41 bankSub
  have prefixSub : parser⊆range := Finset.subset_insert ..
  obtain ⟨s,padPC,parsed,inA,outA,coinA,maskA,keepA,writtenA⟩:=
    run_projection_padding_masked site.padding ω c pc lim safe key (initWords seeds) heap
  let a:=run P ω c s
  have occupied : ProjectionJobHeap a d q base jobs frames (hashPrime b) ⟨parsedHashState L b (hashPrime b) seeds key,[]⟩ := by
    simpa only [parsedHashState,projectionParserStep,len,List.foldl_append] using parsed.heap
  have carry : 45∉parser := by
    have free:=caller_outside_projection (base:=base) (w:=w) (jobs:=jobs) (frames:=frames) (d:=d) (q:=q)
      (j:=45) (by decide) (by omega)
    change 45∉insert 56 (projectionWordCells∪(projectionBitCells∪banks))
    simp only [Finset.mem_insert,Finset.mem_union,not_or,ne_eq]
    exact ⟨by decide,by decide,by decide,free⟩
  obtain ⟨t,done,value,inB,outB,coinB,maskB,usedB⟩:=flush_projection_hash_to_parent_masked site.flush site.finish seed key len long
    lim.ordinary fit ω a padPC ((congrArg BitVec.toNat (keepA _ carry)).trans width) occupied lim.wide
    (by omega) (prime_interval b lim.ordinary).2 lim.mulFit lim.apart lim.countFit lim.endJobs lim.jobCap lim.endFrames lim.frameCap
  refine ⟨s+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨done,value,inB.trans inA,outB.trans outA,coinB.trans coinA,maskA.trans maskB,?_,?_⟩
  · intro j away
    exact ((usedB t le_rfl).2.1 j (fun h=> away (finSub h))).trans (keepA j (fun h=> away (prefixSub h)))
  · have pre := (writtenA s le_rfl).trans (Finset.union_subset_union_right prefixSub)
    have last := (usedB t le_rfl).1.trans (Finset.union_subset pre (finSub.trans Finset.subset_union_right))
    intro u hu
    exact (run_written_mono P ω c hu).trans (by rw [run_add]; exact last)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

theorem run_last_projection_label_to_parent_masked {P : Program} {w L b base jobs frames entry σ m i : Nat}
    (site : ProjectionLastLabelAt P entry) (seed : HSeed L b) (previous : List Label) (x : Label)
    (legal : Coded σ m i x) (labelFit : levelBits σ m i ≤ w)
    (length : (keyOf σ m i (previous++[x])).length=L) (long : b < L) (fit : b ≤ w) (safe : 58 ≤ base)
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry) (width : (c.mem 45).toNat=b)
    (label : c.mem 56=packedLabelWord w σ m i x) (bits : (c.mem 57).toNat=levelBits σ m i) :
    let seeds:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
    let d:=seeds.length
    let region:=insert 41 (insert 56 (projectionWordCells∪projectionParserCells w base jobs frames d (hashQ b)))
    ProjectionLimits w d b base jobs frames →
    ProjectionParserAt c d b base jobs frames ((keyOf σ m i previous).foldl (projectionParserStep b d) ((0,0),initWords seeds)) →
    ∃ t,let z:=run P ω c t
      z.pc=entry+1046 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed (keyOf σ m i (previous++[x])))).toNat ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d (hashQ b) base jobs frames c z ∧ (∀ j∉region,z.mem j=c.mem j) ∧
      ∀ u ≤ t,(run P ω c u).written⊆c.written∪region := by
  intro seeds d region limits heap
  let prefixCells:=projectionWordCells∪projectionParserCells w base jobs frames d (hashQ b)
  have inc : prefixCells⊆region := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  obtain ⟨n,atEnd,next,_,_,ins,outs,coins,mask,keep,writes⟩:=run_projection_label_masked site.label ω limits safe previous x
    legal labelFit c pc ((0,0),initWords seeds) heap label bits
  let a:=run P ω c n
  have free : 45∉prefixCells := by
    have h:=caller_outside_projection (w:=w) (base:=base) (jobs:=jobs) (frames:=frames) (d:=d) (q:=hashQ b)
      (j:=45) (by decide) (by omega)
    change 45∉projectionWordCells∪(projectionBitCells∪_)
    simp only [Finset.mem_union,not_or]
    exact ⟨by decide,by decide,by simpa only [Finset.mem_union,not_or] using h⟩
  obtain ⟨s,landed,digest,inR,outR,coinR,maskR,kept,used⟩:=run_parsed_hash_to_parent_masked site.finish seed
    (keyOf σ m i (previous++[x])) length long fit safe ω a atEnd ((congrArg BitVec.toNat (keep 45 free)).trans width) limits next
  refine ⟨n+s,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨landed,digest,inR.trans ins,outR.trans outs,coinR.trans coins,mask.trans maskR,fun j hj=>(kept j hj).trans (keep j (fun h=> hj (inc h))),?_⟩
  intro u hu
  have first := (writes n le_rfl).trans (Finset.union_subset_union_right inc)
  have last := (used s le_rfl).trans (Finset.union_subset first Finset.subset_union_right)
  exact (run_written_mono P ω c hu).trans (by rw [run_add]; exact last)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupDispatch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem SavedProjectionAt.groupFrame {w d b base jobs frames : Nat} {c e : Config w}
    {s : ProjectionParserWords} (im : SavedProjectionAt c d b base jobs frames s) (safe : 60 ≤ base)
    (same : ∀ j,j ≠ 37 → j ≠ 58 → j ≠ 59 → e.mem j=c.mem j) :
    SavedProjectionAt e d b base jobs frames s := by
  have bit (j : Nat) : readBit e.mem base j=readBit c.mem base j := by
    have ge:=Nat.le_add_right base (j/w)
    unfold readBit; rw [same _ (by omega) (by omega) (by omega)]
  have registers : JobLoopRegs e d (hashQ b) base jobs frames (hashPrime b) := by
    obtain ⟨a,b,c,d,e,f,g,h⟩:=im.regs
    constructor <;> rw [same _ (by decide) (by decide) (by decide)] <;> assumption
  refine ⟨registers,?_,?_,im.length,im.fits,im.first,im.second,im.countBound,im.valueBound,?_,trivial⟩
  · intro i f eq j hj; exact (bit _).trans (im.frameBank i f eq j hj)
  · intro j hj; exact (bit _).trans (im.jobBank j hj)
  · intro j hj; exact (bit _).trans (im.controls.1 j hj)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupRun -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

theorem continue_keeps_headers {w b d base jobs frames j : Nat} (safe : 60 ≤ base)
    (index : j=45 ∨ j=46 ∨ j=58) : j∉projectionContinueCells w b base jobs frames d := by
  have low : 38 ≤ j := by omega
  have high : j < base := by omega
  have kernel:=caller_outside_projection (w:=w) (base:=base) (jobs:=jobs) (frames:=frames) (d:=d)
    (q:=hashQ b) low high
  let off:=frames+d*(4*hashQ b+2)
  have addr:=Nat.le_add_right base (off/w)
  have put : j∉putFieldCells base off w := by
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or];omega
  have hw : j∉projectionWordCells := by rcases index with rfl|rfl|rfl <;> decide
  have hr : j∉resumeLabelCells := by rcases index with rfl|rfl|rfl <;> decide
  have hb : j∉projectionBitCells := by rcases index with rfl|rfl|rfl <;> decide
  have hp : j∉regCells pauseLabelArgs := by rcases index with rfl|rfl|rfl <;> decide
  change j∉resumeLabelCells∪(projectionWordCells∪(projectionBitCells∪_))∪insert 12 (regCells pauseLabelArgs∪putFieldCells base off w)
  simp only [Finset.mem_union,Finset.mem_insert,not_or] at kernel ⊢
  exact ⟨⟨hr,hw,hb,kernel⟩,by omega,hp,put⟩

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupDispatch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

theorem replay_group_dispatch {P : Program} {w entry n : Nat}
    (site : ReplayGroupAt P entry) (ω : Nat→BitVec w) (c : Config w)
    (pc : c.pc=entry) (count : (c.mem 58).toNat=n+1) (small : 2*(n+1) < 2^w) :
    let a:=run P ω c 9
    a.pc=(if n=0 then entry+424 else entry+9) ∧ a.mem 37=(if n=0 then c.mem 40 else c.mem 39) ∧
    (a.mem 58).toNat=n ∧ a.input=c.input ∧ a.output=c.output ∧ a.coinPos=c.coinPos ∧
    (∀ j,j ≠ 37 → j ≠ 58 → j ≠ 59 → a.mem j=c.mem j) ∧ a.written⊆c.written∪{37,58,59} := by
  let f:=run P ω c 8
  obtain ⟨loc,mem,inp,out,coin,wr⟩:=reg_circuit P ω replayDispatchOps c (pc.symm ▸ site.dispatch)
  change f.mem=regEval replayDispatchOps c.mem at mem
  have hw : 0< w := by by_contra! z;have hz:=Nat.eq_zero_of_le_zero z;subst w;simp at small
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have next : (c.mem 58-1).toNat=n := by
    have ge : (1:BitVec w) ≤ c.mem 58 := by rw [BitVec.le_def,one,count];omega
    rw [BitVec.toNat_sub_of_le ge,one,count,Nat.add_sub_cancel]
  have form : f.mem 59=(c.mem 58-1)-1 := by rw [mem];rfl
  have rem : (f.mem 58).toNat=n := by rw [mem];exact next
  have sign : (f.mem 59).msb=decide (n=0) := by rw [form,header_zero_test hw _ (by rw [next];omega),next]
  have label : f.mem 37=(if n=0 then c.mem 40 else c.mem 39) := by
    rw [mem];change c.mem 39 + ((1 : BitVec w)/c.mem 58)*(c.mem 40-c.mem 39)=_
    by_cases z : n=0
    · have flag : (1 : BitVec w)/c.mem 58=1 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv,one,count,z]
      rw [flag,if_pos z,one_mul];abel
    · have flag : (1 : BitVec w)/c.mem 58=0 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv,one,count,Nat.div_eq_of_lt (by omega)];rfl
      rw [flag,if_neg z,zero_mul,add_zero]
  let e:Config w:={f with pc:=if n=0 then entry+424 else entry+9}
  have pp : f.pc=entry+8 := loc.trans (congrArg (·+8) pc)
  have done:run P ω c 9=e := by
    rw [show 9=8+1 from rfl,run_succ];change step P ω f=_
    rw [step,pp,site.test];by_cases z:n=0 <;> simp [sign,e,z]
  have cells : regCells replayDispatchOps⊆({37,58,59}:Finset Nat) := by decide
  dsimp only
  rw [done]
  refine ⟨rfl,label,rem,inp,out,coin,?_,?_⟩
  · intro j h37 h58 h59
    change f.mem j=_
    rw [mem]
    apply regEval_preserves
    intro h
    simpa [h37,h58,h59] using cells h
  · change f.written⊆_
    exact wr ▸ Finset.union_subset_union_right cells

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupReplay -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

theorem replay_keeps_low {w b d base jobs frames j : Nat} (safe : 60 ≤ base) (which : j=39 ∨ j=40)
    : j∉projectionContinueCells w b base jobs frames d := by
  have low : 38 ≤ j := by omega
  have high : j < base := by omega
  have kernel:=caller_outside_projection (w:=w) (base:=base) (jobs:=jobs) (frames:=frames) (d:=d)
    (q:=hashQ b) low high
  let off:=frames+d*(4*hashQ b+2)
  have addr:=Nat.le_add_right base (off/w)
  have put : j∉putFieldCells base off w := by
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or];omega
  have hw : j∉projectionWordCells := by rcases which with rfl|rfl <;> decide
  have hr : j∉resumeLabelCells := by rcases which with rfl|rfl <;> decide
  have hb : j∉projectionBitCells := by rcases which with rfl|rfl <;> decide
  have hp : j∉regCells pauseLabelArgs := by rcases which with rfl|rfl <;> decide
  change j∉resumeLabelCells∪(projectionWordCells∪(projectionBitCells∪_))∪insert 12 (regCells pauseLabelArgs∪putFieldCells base off w)
  simp only [Finset.mem_union,Finset.mem_insert,not_or] at kernel ⊢
  exact ⟨⟨hr,hw,hb,kernel⟩,by omega,hp,put⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedRead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem projection_seed_pair_fits {q : ℕ} (z : ℕ×ℕ) (fst : z.1<2^q) (snd : z.2<2^q) :
    projectionSeedPair q z<2^(2*q) := by
  rw [projectionSeedPair,Nat.two_mul,Nat.pow_add]
  have upper := Nat.mul_le_mul_left (2^q) (show z.2+1≤2^q by omega)
  rw [Nat.mul_add,Nat.mul_one] at upper
  omega

theorem projection_seed_pair_bits {w d q base origin : ℕ} {c : Config w} (row : Fin d→ℕ×ℕ)
    (image : ProjectionSeedsAt c base origin q row) (r : Fin d) (fst : (row r).1<2^q)
    (j : ℕ) (bit : j<2*q) :
    readBit c.mem base (origin+q*(2*r.val)+j)=(projectionSeedPair q (row r)).testBit j := by
  rw [Nat.add_assoc,projectionSeedPair,Nat.testBit_two_pow_mul_add _ fst]
  by_cases lo : j< q
  · have room := counter_seed_position (D:=d) r false lo
    simp only [Bool.toNat_false,Nat.add_zero] at room
    rw [image _ room,if_pos lo]
    simpa using counter_seed_coordinate row r false lo
  · have upper : j-q< q := by omega
    have pos : q*(2*r.val+1)+(j-q)=q*(2*r.val)+j := by rw [Nat.mul_add,Nat.mul_one]; omega
    have room := counter_seed_position (D:=d) r true upper
    simp only [Bool.toNat_true,pos] at room
    rw [image _ room,←pos,if_neg lo]
    simpa using counter_seed_coordinate row r true upper

theorem read_projection_seed {P : Program} {w d q base origin entry : ℕ} (row : Fin d→ℕ×ℕ)
    (r : Fin d) (fst : (row r).1<2^q) (snd : (row r).2<2^q)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (site : ∀ j<16,P[entry+j]?=getFieldCode[j]?)
    (image : ProjectionSeedsAt c base origin q row) (hw : 0< w) (wide : 2*q≤ w)
    (offset : (c.mem 1).toNat=origin+q*(2*r.val)) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=2*q)
    (safe : 11≤ base) (addr : base+(origin+q*(2*r.val))/w+1<2^w) :
    let z:=run P ω c 16
    z.pc=entry+16 ∧ (z.mem 7).toNat=projectionSeedPair q (row r) ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j∉getFieldCells,z.mem j=c.mem j) ∧
    ∀ u≤16,(run P ω c u).written⊆c.written∪getFieldCells := by
  obtain ⟨loc,ins,outs,coins,read,keep,writes⟩:=inline_packed_field_read site ω c pc hw wide offset word area field safe addr
  have slots : SlotsAt c.mem base (origin+q*(2*r.val)) (2*q) [projectionSeedPair q (row r)] :=
    ⟨projection_seed_pair_bits row image r fst,trivial⟩
  have fit:=projection_seed_pair_fits (row r) fst snd
  have eq:=slot_read_exact [] slots fit _ read
  have val : ((run P ω c 16).mem 7).toNat=projectionSeedPair q (row r) := by
    rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fit.trans_le (Nat.pow_le_pow_right (by decide) wide))]
  exact ⟨loc,val,ins,outs,coins,keep,writes⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedSlot -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem initial_projection_bits (q : ℕ) (z : ℕ×ℕ) :
    packedFrameValue q (initialProjectionFrame z)=projectionSeedPair q z*2^(2*q+2) := by
  simp only [packedFrameValue,initialProjectionFrame,frameDigits,projectionSeedPair,Nat.zero_add,Nat.two_mul q,Nat.pow_add]
  rw [show 2^2=4 from rfl]
  ac_rfl

theorem initialize_projection_slot {P : Program} {w d q base seedOrigin frameOrigin entry : ℕ}
    (site : SeedSlotAt P entry) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (row : Fin d→ℕ×ℕ) (r : Fin d) (image : ProjectionSeedsAt c base seedOrigin q row)
    (fst : (row r).1<2^q) (snd : (row r).2<2^q) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (readPos : (c.mem 18).toNat=seedOrigin+q*(2*r.val)) (writePos : (c.mem 19).toNat=frameOrigin+r.val*(4*q+2))
    (shift : (c.mem 12).toNat=q) (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base)
    (stride : (c.mem 23).toNat=4*q+2) (srcCap : base+(seedOrigin+q*(2*r.val))/w+1<2^w)
    (dstCap : base+(frameOrigin+r.val*(4*q+2))/w+1<2^w) :
    let off:=frameOrigin+r.val*(4*q+2)
    let e:=run P ω c 54
    e.pc=entry+54 ∧
    (∀ j,readBit e.mem base j=if off≤ j ∧ j< off+(4*q+2) then
      (packedFrameValue q (initialProjectionFrame (row r))).testBit (j-off) else readBit c.mem base j) ∧
    e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
    (∀ j,16≤ j → j< base → e.mem j=c.mem j) ∧
    ∀ t≤54,(run P ω c t).written⊆c.written∪putFieldCells base off w := by
  intro off e
  let a:=run P ω c 4
  obtain ⟨pcA,memA,inA,outA,coinA,wrA⟩:=reg_circuit P ω seedLoadArgs c (by rw [pc]; exact site.args)
  change a.mem=regEval seedLoadArgs c.mem at memA
  have aPc : a.pc=entry+4 := pcA.trans (congrArg (·+4) pc)
  have double : q+q<2^w := by
    have bound:= (c.mem 23).isLt; rw [stride] at bound; omega
  have index : (a.mem 1).toNat=seedOrigin+q*(2*r.val) ∧ (a.mem 2).toNat=w ∧
      (a.mem 3).toNat=base ∧ (a.mem 4).toNat=2*q := by
    rw [memA]; simp [seedLoadArgs,regEval,Assignment.apply,RegOp.eval,readPos,word,area,
      BitVec.toNat_add,shift,Nat.mod_eq_of_lt double,Nat.two_mul]
  have saveA (j : ℕ) (h : 4< j) : a.mem j=c.mem j := by
    rw [memA]; apply regEval_preserves
    change j∉({1,2,3,4}:Finset ℕ); simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have old : ProjectionSeedsAt a base seedOrigin q row := by
    intro j h
    apply Eq.trans _ (image j h); unfold readBit
    rw [saveA _ ((show 4< base by omega).trans_le (Nat.le_add_right _ _))]
  let b:=run P ω a 16
  obtain ⟨pcB,seed,inB,outB,coinB,keepB,wrB⟩:=read_projection_seed row r fst snd ω a aPc site.read old
    (by omega) (by omega) index.1 index.2.1 index.2.2.1 index.2.2.2 (by omega) srcCap
  have saveB (j : ℕ) (h : 10< j) : b.mem j=c.mem j :=
    (keepB j (by simp only [getFieldCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega)).trans (saveA j (by omega))
  have num (j : ℕ) (h : 10< j) := congrArg BitVec.toNat (saveB j h)
  have b4 : (b.mem 4).toNat=2*q := (congrArg BitVec.toNat (keepB 4 (by decide))).trans index.2.2.2
  let z:=run P ω b 8
  obtain ⟨pcZ,memZ,inZ,outZ,coinZ,wrZ⟩:=reg_circuit P ω seedStoreArgs b (by rw [show b.pc=entry+20 from pcB]; exact site.setup)
  change z.mem=regEval seedStoreArgs b.mem at memZ
  have zp : z.pc=entry+28 := pcZ.trans (congrArg (·+8) (show b.pc=entry+20 from pcB))
  have positive : 0<2^q := Nat.pow_pos (by decide)
  have size := (frame_digits_fit q 0 0 0 (row r).1 (row r).2 (by decide) positive positive fst snd).trans_le
    (Nat.pow_le_pow_right (by decide) wide)
  have valFit : projectionSeedPair q (row r)*2^(2*q+2)<2^w := by
    rw [←initial_projection_bits]; exact size
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have bound : 2*q+2<2^w := by have h:=(c.mem 23).isLt; rw [stride] at h; omega
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (show 1+1<2^w by omega)]
  have amount : (b.mem 4+((1:BitVec w)+1)).toNat=2*q+2 := by rw [BitVec.toNat_add,b4,two,Nat.mod_eq_of_lt bound]
  have digit : (b.mem 7 <<< (b.mem 4+((1:BitVec w)+1)).toNat).toNat=packedFrameValue q (initialProjectionFrame (row r)) := by
    rw [BitVec.toNat_shiftLeft,amount,show (b.mem 7).toNat=projectionSeedPair q (row r) from seed,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt valFit,initial_projection_bits]
  have args : (z.mem 15).toNat=packedFrameValue q (initialProjectionFrame (row r)) ∧
      (z.mem 1).toNat=off ∧ (z.mem 2).toNat=w ∧ (z.mem 3).toNat=base ∧ (z.mem 4).toNat=4*q+2 := by
    rw [memZ]; refine ⟨digit,?_,?_,?_,?_⟩ <;> simp only [seedStoreArgs,regEval,List.foldl_cons,List.foldl_nil,
      Assignment.apply,RegOp.eval,Function.update,ite_true,ite_false,dite_true,dite_false,Nat.reduceEqDiff,BitVec.or_self]
    · exact (num 19 (by decide)).trans writePos
    · exact (num 21 (by decide)).trans word
    · exact (num 22 (by decide)).trans area
    · exact (num 23 (by decide)).trans stride
  have saveZ (j : ℕ) (h : 15< j) : z.mem j=c.mem j := by
    apply Eq.trans _ (saveB j (by omega)); rw [memZ]; apply regEval_preserves
    change j∉({10,11,14,15,1,2,3,4}:Finset ℕ); simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  obtain ⟨loc,ins,outs,coins,bits,keep,used⟩:=inline_packed_field_store site.store ω z zp (by omega) wide
    args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 (by omega) dstCap
  have finish : e=run P ω z 26 := by change run P ω c (((4+16)+8)+26)=_; rw [run_add,run_add,run_add]
  let bank:=putFieldCells base off w
  have low : Finset.range 16⊆bank := Finset.subset_union_left
  have uA : a.written⊆c.written∪bank := by
    change (run P ω c seedLoadArgs.length).written⊆_; rw [wrA]
    exact Finset.union_subset_union_right ((by decide : regCells seedLoadArgs⊆Finset.range 16).trans low)
  have uB := (wrB 16 le_rfl).trans (Finset.union_subset uA
    (((by decide : getFieldCells⊆Finset.range 16).trans low).trans Finset.subset_union_right))
  have uZ : z.written⊆c.written∪bank := by
    change (run P ω b seedStoreArgs.length).written⊆_; rw [wrZ]
    exact Finset.union_subset uB (((by decide : regCells seedStoreArgs⊆Finset.range 16).trans low).trans Finset.subset_union_right)
  have allUsed := (used 26 le_rfl).trans (Finset.union_subset uZ Finset.subset_union_right)
  rw [finish]
  refine ⟨loc,?_,ins.trans (inZ.trans (inB.trans inA)),outs.trans (outZ.trans (outB.trans outA)),
    coins.trans (coinZ.trans (coinB.trans coinA)),?_,?_⟩
  · intro j
    rw [bits]; split
    · change (z.mem 15).toNat.testBit _=_; rw [args.1]
    · unfold readBit; rw [saveZ _ ((show 15< base by omega).trans_le (Nat.le_add_right _ _))]
  · intro j lo hi
    apply (keep j ?_).trans (saveZ j (by omega))
    have g:=hi.trans_le (Nat.le_add_right base (off/w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range,not_or]; omega
  · intro t ht
    exact (run_written_mono P ω c ht).trans (by change e.written⊆_; rw [finish]; exact allUsed)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedClear -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem clear_projection_slot {P : Program} {w base off width entry : ℕ}
    (site : SeedClearAt P entry) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (pos : (c.mem 20).toNat=off) (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base)
    (stride : (c.mem 23).toNat=width) (hw : 0< w) (wide : width≤ w)
    (safe : 16≤ base) (cap : base+off/w+1<2^w) :
    let e:=run P ω c 31
    e.pc=entry+31 ∧ (∀ j,readBit e.mem base j=if off≤ j ∧ j< off+width then false else readBit c.mem base j) ∧
    e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
    (∀ j,16≤ j → j< base → e.mem j=c.mem j) ∧
    ∀ t≤31,(run P ω c t).written⊆c.written∪putFieldCells base off w := by
  let a:=run P ω c 5
  obtain ⟨atA,mem,ina,outa,coina,wra⟩:=reg_circuit P ω seedClearArgs c (by rw [pc]; exact site.args)
  have loc : a.pc=entry+5 := atA.trans (congrArg (·+5) pc)
  change a.mem=regEval seedClearArgs c.mem at mem
  have args : a.mem 15=0 ∧ (a.mem 1).toNat=off ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=width := by
    rw [mem]; simp [seedClearArgs,regEval,Assignment.apply,RegOp.eval,pos,word,area,stride]
  have save (j : ℕ) (hi : 16≤ j) : a.mem j=c.mem j := by
    rw [mem]; apply regEval_preserves
    change j∉({15,1,2,3,4}:Finset ℕ); simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  obtain ⟨done,ins,outs,coins,bits,keep,writes⟩:=inline_packed_field_store site.store ω a loc hw wide
    args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 safe cap
  have eqRun : run P ω c 31=run P ω a 26 := by change run P ω c (5+26)=_; rw [run_add]
  have earlier : a.written⊆c.written∪putFieldCells base off w := by
    change (run P ω c seedClearArgs.length).written⊆_; rw [wra]
    exact Finset.union_subset_union_right ((by decide : regCells seedClearArgs⊆Finset.range 16).trans Finset.subset_union_left)
  dsimp only
  rw [eqRun]
  refine ⟨done,?_,ins.trans ina,outs.trans outa,coins.trans coina,?_,?_⟩
  · intro j; rw [bits]; split
    · rw [args.1]; simp
    · unfold readBit; rw [save _ (safe.trans (Nat.le_add_right _ _))]
  · intro j lo hi
    apply (keep j ?_).trans (save j lo)
    have h:=hi.trans_le (Nat.le_add_right base (off/w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  · intro u hu
    exact (run_written_mono P ω c hu).trans (by rw [eqRun]; exact (writes 26 le_rfl).trans (Finset.union_subset earlier Finset.subset_union_right))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedControl -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem SeedInitRegs.transport {w d q base seeds frames jobs p i : ℕ} {c e : Config w}
    (r : SeedInitRegs c d q base seeds frames jobs p i) (safe : 38≤ base)
    (keep : ∀ j,16≤ j → j< base → e.mem j=c.mem j) : SeedInitRegs e d q base seeds frames jobs p i := by
  have num (j : ℕ) (lo : 16≤ j) (hi : j< base) := congrArg BitVec.toNat (keep j lo hi)
  exact ⟨(num 17 (by decide) (by omega)).trans r.depth,(num 18 (by decide) (by omega)).trans r.seedOffset,
    (num 19 (by decide) (by omega)).trans r.frameOffset,(num 20 (by decide) (by omega)).trans r.jobOffset,
    (num 21 (by decide) (by omega)).trans r.word,(num 22 (by decide) (by omega)).trans r.area,
    (num 23 (by decide) (by omega)).trans r.stride,(num 30 (by decide) (by omega)).trans r.jobBase,
    (num 31 (by decide) (by omega)).trans r.frameBase,(num 32 (by decide) (by omega)).trans r.modulus,
    (num 33 (by decide) (by omega)).trans r.current,(num 36 (by decide) (by omega)).trans r.zeroFst,
    (num 37 (by decide) (by omega)).trans r.zeroSnd⟩

theorem begin_projection_seed {P : Program} {w d q base seeds frames jobs p entry done : ℕ}
    (site : ProjectionSeedInitAt P entry done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (args : JobLoopRegs c d q base jobs frames p) (seedBase : (c.mem 24).toNat=seeds) :
    let z:=run P ω c 6
    z.pc=entry+6 ∧ SeedInitRegs z d q base seeds frames jobs p 0 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j,38≤ j → z.mem j=c.mem j) ∧ z.written⊆c.written∪Finset.range 38 := by
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω seedBeginOps c (by rw [pc]; exact site.beginOps)
  let z:=run P ω c 6
  change z.mem=regEval seedBeginOps c.mem at mem
  have keep (j : ℕ) (outside : j∉regCells seedBeginOps) : z.mem j=c.mem j := by rw [mem]; exact regEval_preserves _ _ _ outside
  have num (j : ℕ) (out : j∉regCells seedBeginOps) := congrArg BitVec.toNat (keep j out)
  refine ⟨loc.trans (congrArg (·+6) pc),?_,ins,outs,coins,fun j hj=> keep j (fun h=> Nat.not_lt_of_ge hj
    (Finset.mem_range.mp ((by decide : regCells seedBeginOps⊆Finset.range 38) h))),?_⟩
  · refine ⟨(num 17 (by decide)).trans args.depth,?_,?_,?_,(num 21 (by decide)).trans args.word,
      (num 22 (by decide)).trans args.area,(num 23 (by decide)).trans args.stride,(num 30 (by decide)).trans args.originAt,
      (num 31 (by decide)).trans args.framesAt,(num 32 (by decide)).trans args.modulus,?_,?_,?_⟩ <;>
      change (z.mem _).toNat=_ <;> rw [mem] <;> simp [seedBeginOps,regEval,Assignment.apply,RegOp.eval,seedBase,args.framesAt,args.originAt]
  · change (run P ω c seedBeginOps.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right (by decide : regCells seedBeginOps⊆Finset.range 38)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedMoves -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedMoves_stride_shift {w q : ℕ} (v : BitVec w) (atWidth : v.toNat=4*q+2) (hw : 3≤ w) :
    ((1:BitVec w)+1).toNat=2 ∧ (v >>> ((1:BitVec w)+1).toNat).toNat=q := by
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have fit := Nat.pow_le_pow_right (n:=2) (by decide) hw
  have small : 2<2^w := (by decide : 2<2^3).trans_le fit
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt small]
  refine ⟨two,?_⟩
  rw [BitVec.toNat_ushiftRight,two,atWidth,Nat.shiftRight_eq_div_pow]
  change (4*q+2)/4=q
  omega

theorem choose_projection_seed {P : Program} {w d q base seeds frames jobs p i entry body done : ℕ}
    (site : SeedChooseAt P entry body done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (reg : SeedInitRegs c d q base seeds frames jobs p i) (hw : 3≤ w) (live : i≤ d) (dFit : 2*d<2^w) :
    let ticks:=if i< d then 5 else 6
    let z:=run P ω c ticks
    z.pc=(if i< d then body else done) ∧ SeedInitRegs z d q base seeds frames jobs p i ∧ (z.mem 12).toNat=q ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ (∀ j,38≤ j → z.mem j=c.mem j) ∧
    z.written⊆c.written∪Finset.range 38 := by
  let a:=run P ω c 4
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω seedChooseOps c (by rw [pc]; exact site.args)
  change a.mem=regEval seedChooseOps c.mem at mem
  have atA : a.pc=entry+4 := loc.trans (congrArg (·+4) pc)
  have sign : (a.mem 35).msb=decide (i< d) := by
    rw [mem]
    change (c.mem 33-c.mem 17).msb=_
    rw [signed_compare _ _ (by rw [reg.current]; omega) (by rw [reg.depth]; omega),reg.current,reg.depth]
  have qval : (a.mem 12).toNat=q := by
    rw [mem]
    exact (lemma92ProjectionSeedMoves_stride_shift _ reg.stride hw).2
  have keep (j : ℕ) (h : j∉regCells seedChooseOps) : a.mem j=c.mem j := by rw [mem]; exact regEval_preserves _ _ _ h
  have val (j : ℕ) (h : j∉regCells seedChooseOps) := congrArg BitVec.toNat (keep j h)
  have newRegs (dst : ℕ) : SeedInitRegs {a with pc:=dst} d q base seeds frames jobs p i :=
    ⟨(val 17 (by decide)).trans reg.depth,(val 18 (by decide)).trans reg.seedOffset,(val 19 (by decide)).trans reg.frameOffset,
     (val 20 (by decide)).trans reg.jobOffset,(val 21 (by decide)).trans reg.word,(val 22 (by decide)).trans reg.area,
     (val 23 (by decide)).trans reg.stride,(val 30 (by decide)).trans reg.jobBase,(val 31 (by decide)).trans reg.frameBase,
     (val 32 (by decide)).trans reg.modulus,(val 33 (by decide)).trans reg.current,
     (val 36 (by decide)).trans reg.zeroFst,(val 37 (by decide)).trans reg.zeroSnd⟩
  have saveHigh (j : ℕ) (hi : 38≤ j) : a.mem j=c.mem j :=
    keep j (fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp ((by decide : regCells seedChooseOps⊆Finset.range 38) h)))
  have charge : a.written⊆c.written∪Finset.range 38 := by
    change (run P ω c seedChooseOps.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right (by decide : regCells seedChooseOps⊆Finset.range 38)
  dsimp only
  by_cases h : i< d
  · simp only [if_pos h]
    have eqn : run P ω c 5={a with pc:=body} := by
      change run P ω c (4+1)=_
      rw [run_succ,step,show (run P ω c 4).pc=entry+4 from atA,site.branch]
      change (if (a.mem 35).msb then _ else _) = _
      rw [sign,decide_eq_true h]; rfl
    rw [eqn]; exact ⟨rfl,newRegs _,qval,ins,outs,coins,saveHigh,charge⟩
  · simp only [if_neg h]
    have branch : run P ω c 5={a with pc:=entry+5} := by
      change run P ω c (4+1)=_
      rw [run_succ,step,show (run P ω c 4).pc=entry+4 from atA,site.branch]
      change (if (a.mem 35).msb then _ else _) = _
      rw [sign,decide_eq_false h]; rfl
    have eqn : run P ω c 6={a with pc:=done} := by
      change run P ω c (5+1)=_
      rw [run_succ,branch,step,site.finish]
    rw [eqn]; exact ⟨rfl,newRegs _,qval,ins,outs,coins,saveHigh,charge⟩

theorem advance_projection_seed {P : Program} {w d q base seeds frames jobs p i entry loop : ℕ}
    (site : SeedNextAt P entry loop) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (reg : SeedInitRegs c d q base seeds frames jobs p i) (hw : 3≤ w)
    (ix : i+1<2^w) (seedCap : seeds+q*(2*(i+1))<2^w) (frameCap : frames+(i+1)*(4*q+2)<2^w)
    (jobCap : jobs+(i+1)*(4*q+2)<2^w) :
    let z:=run P ω c 9
    z.pc=loop ∧ SeedInitRegs z d q base seeds frames jobs p (i+1) ∧ z.input=c.input ∧ z.output=c.output ∧
    z.coinPos=c.coinPos ∧ (∀ j,38≤ j → z.mem j=c.mem j) ∧ z.written⊆c.written∪Finset.range 38 := by
  let a:=run P ω c 8
  obtain ⟨pos,mem,ins,outs,coins,writes⟩:=reg_circuit P ω seedNextOps c (by rw [pc]; exact site.args)
  have atA : a.pc=entry+8 := pos.trans (congrArg (·+8) pc)
  have finish : run P ω c 9={a with pc:=loop} := by
    change run P ω c (8+1)=_; rw [run_succ,step,show (run P ω c 8).pc=entry+8 from atA,site.back]
  change a.mem=regEval seedNextOps c.mem at mem
  let delta:=c.mem 23 >>> ((1:BitVec w)+1).toNat
  have qval : delta.toNat=q := (lemma92ProjectionSeedMoves_stride_shift _ reg.stride hw).2
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have dval : (delta+delta).toNat=q+q := by
    rw [BitVec.toNat_add,qval,Nat.mod_eq_of_lt]
    have k:=(c.mem 23).isLt; rw [reg.stride] at k; omega
  have seedStep : seeds+q*(2*(i+1))=seeds+q*(2*i)+(q+q) := by
    rw [Nat.mul_succ 2 i,Nat.mul_add,Nat.mul_two]; omega
  have frameStep (v : ℕ) : v+(i+1)*(4*q+2)=v+i*(4*q+2)+(4*q+2) := by rw [Nat.succ_mul i]; omega
  have srcVal : (c.mem 18+(delta+delta)).toNat=seeds+q*(2*(i+1)) := by
    rw [BitVec.toNat_add,reg.seedOffset,dval,←seedStep,Nat.mod_eq_of_lt seedCap]
  have frVal : (c.mem 19+c.mem 23).toNat=frames+(i+1)*(4*q+2) := by
    rw [BitVec.toNat_add,reg.frameOffset,reg.stride,←frameStep,Nat.mod_eq_of_lt frameCap]
  have jobVal : (c.mem 20+c.mem 23).toNat=jobs+(i+1)*(4*q+2) := by
    rw [BitVec.toNat_add,reg.jobOffset,reg.stride,←frameStep,Nat.mod_eq_of_lt jobCap]
  have ixVal : (c.mem 33+1).toNat=i+1 := by rw [BitVec.toNat_add,reg.current,one,Nat.mod_eq_of_lt ix]
  have keep (j : ℕ) (h : j∉regCells seedNextOps) : a.mem j=c.mem j := by rw [mem]; exact regEval_preserves _ _ _ h
  have val (j : ℕ) (h : j∉regCells seedNextOps) := congrArg BitVec.toNat (keep j h)
  dsimp only; rw [finish]
  refine ⟨rfl,?_,ins,outs,coins,fun j hj=> keep j (fun h=> Nat.not_lt_of_ge hj
    (Finset.mem_range.mp ((by decide : regCells seedNextOps⊆Finset.range 38) h))),?_⟩
  · refine ⟨(val 17 (by decide)).trans reg.depth,?_,?_,?_,(val 21 (by decide)).trans reg.word,
      (val 22 (by decide)).trans reg.area,(val 23 (by decide)).trans reg.stride,(val 30 (by decide)).trans reg.jobBase,
      (val 31 (by decide)).trans reg.frameBase,(val 32 (by decide)).trans reg.modulus,?_,
      (val 36 (by decide)).trans reg.zeroFst,(val 37 (by decide)).trans reg.zeroSnd⟩ <;>
      change (a.mem _).toNat=_ <;> rw [mem]
    · exact srcVal
    · exact frVal
    · exact jobVal
    · exact ixVal
  · change (run P ω c seedNextOps.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right (by decide : regCells seedNextOps⊆Finset.range 38)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedPrefix -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

private theorem lemma92ProjectionSeedPrefix_separated {a n b m x off len : ℕ} (h : BitRangesApart a n b m)
    (lo : a≤ x) (hi : x< a+n) (start : b≤ off) (stop : off+len≤ b+m) : ¬(off≤ x ∧ x< off+len) := by
  rcases h with h|h <;> omega

private theorem lemma92ProjectionSeedPrefix_field_end (origin width i count : ℕ) (hi : i< count) :
    origin+i*width+width≤ origin+count*width := by
  have bound:=Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at bound
  omega

private theorem lemma92ProjectionSeedPrefix_earlier_field (origin width i k j : ℕ) (earlier : k < i) (inside : j< width) :
    ¬(origin+i*width≤ origin+k*width+j ∧ origin+k*width+j< origin+i*width+width) := by
  have bound:=lemma92ProjectionSeedPrefix_field_end origin width k i earlier
  omega

theorem SeedPrefix.transfer {w d base seeds frames jobs q m n : ℕ} {c e : Config w} {row : Fin d→ℕ×ℕ}
    (old : SeedPrefix c base seeds frames jobs q row m n) (same : ∀ j,readBit e.mem base j=readBit c.mem base j) :
    SeedPrefix e base seeds frames jobs q row m n :=
  ⟨fun j hj=>(same _).trans (old.retained j hj), fun r hr j hj=>(same _).trans (old.frameAt r hr j hj),
   fun k hk j hj=>(same _).trans (old.jobAt k hk j hj)⟩

theorem SeedPrefix.clear {w d base seeds frames jobs q i : ℕ} {c e : Config w} {row : Fin d→ℕ×ℕ}
    (old : SeedPrefix c base seeds frames jobs q row i i) (live : i≤ d)
    (sep : BitRangesApart seeds (q*(2*d)) jobs ((d+1)*(4*q+2)))
    (apart : ProjectionBanksApart d q frames jobs)
    (mask : ∀ j,readBit e.mem base j=if jobs+i*(4*q+2)≤ j ∧ j< jobs+i*(4*q+2)+(4*q+2) then false else readBit c.mem base j) :
    SeedPrefix e base seeds frames jobs q row i (i+1) := by
  let width:=4*q+2
  have stop:=lemma92ProjectionSeedPrefix_field_end jobs width i (d+1) (by omega)
  constructor
  · intro j hj
    rw [mask,if_neg (lemma92ProjectionSeedPrefix_separated sep (Nat.le_add_right _ _) (Nat.add_lt_add_left hj seeds)
        (Nat.le_add_right jobs (i*width)) stop)]
    exact old.retained j hj
  · intro r hr j hj
    have fr:=lemma92ProjectionSeedPrefix_field_end frames width r.val d r.isLt
    rw [mask,if_neg (lemma92ProjectionSeedPrefix_separated apart (by omega : frames≤ frames+r.val*width+j) (by dsimp [width] at fr ⊢; omega)
      (Nat.le_add_right jobs (i*width)) stop)]
    exact old.frameAt r hr j hj
  · intro k hk j hj
    by_cases eq : k=i
    · subst k
      rw [mask,if_pos ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩]
    · rw [mask,if_neg (lemma92ProjectionSeedPrefix_earlier_field jobs width i k j (by omega) hj)]
      exact old.jobAt k (by omega) j hj

theorem SeedPrefix.setFrame {w d base seeds frames jobs q i : ℕ} {c e : Config w} {row : Fin d→ℕ×ℕ}
    (old : SeedPrefix c base seeds frames jobs q row i (i+1)) (live : i< d)
    (sep : BitRangesApart seeds (q*(2*d)) frames (d*(4*q+2))) (apart : ProjectionBanksApart d q frames jobs)
    (mask : ∀ j,readBit e.mem base j=if frames+i*(4*q+2)≤ j ∧ j< frames+i*(4*q+2)+(4*q+2) then
      (packedFrameValue q (initialProjectionFrame (row ⟨i,live⟩))).testBit (j-(frames+i*(4*q+2))) else readBit c.mem base j) :
    SeedPrefix e base seeds frames jobs q row (i+1) (i+1) := by
  let width:=4*q+2
  have stop:=lemma92ProjectionSeedPrefix_field_end frames width i d live
  constructor
  · intro j hj
    rw [mask,if_neg (lemma92ProjectionSeedPrefix_separated sep (Nat.le_add_right _ _) (Nat.add_lt_add_left hj seeds)
        (Nat.le_add_right frames (i*width)) stop)]
    exact old.retained j hj
  · intro r hr j hj
    by_cases eq : r.val=i
    · obtain rfl:=eq
      rw [mask,if_pos ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩,Nat.add_sub_cancel_left]
    · rw [mask,if_neg (lemma92ProjectionSeedPrefix_earlier_field frames width i r.val j (by omega) hj)]
      exact old.frameAt r (by omega) j hj
  · intro k hk j hj
    have jr:=lemma92ProjectionSeedPrefix_field_end jobs width k (d+1) (by omega)
    have other : BitRangesApart jobs ((d+1)*width) frames (d*width):=apart.symm
    rw [mask,if_neg (lemma92ProjectionSeedPrefix_separated other (by omega : jobs≤ jobs+k*width+j) (by dsimp [width] at jr ⊢; omega)
      (Nat.le_add_right frames (i*width)) stop)]
    exact old.jobAt k hk j hj

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedInvariant -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem SeedRun.trans {w base frames jobs d q : ℕ} {P : Program} {ω : ℕ→BitVec w} {a b c : Config w}
    (ab : SeedRun P ω base frames jobs d q a b) (bc : SeedRun P ω base frames jobs d q b c) :
    SeedRun P ω base frames jobs d q a c := by
  obtain ⟨t,rfl⟩:=ab.reaches
  obtain ⟨u,rfl⟩:=bc.reaches
  exact ⟨⟨t+u,run_add P ω a t u⟩,bc.input.trans ab.input,bc.output.trans ab.output,bc.coin.trans ab.coin,
    bc.charge.trans (Finset.union_subset ab.charge Finset.subset_union_right),fun j h=>(bc.outside j h).trans (ab.outside j h)⟩

theorem seed_ram_bits {w base : ℕ} {c e : Config w} (safe : 38≤ base) (same : ∀ j,38≤ j → e.mem j=c.mem j) :
    ∀ j,readBit e.mem base j=readBit c.mem base j := by
  intro j; unfold readBit; rw [same _ (safe.trans (Nat.le_add_right _ _))]

theorem seed_regs_within {w base jobs frames d q : ℕ} : Finset.range 38⊆SeedCells w base jobs frames d q :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem seed_field_within {w base a d q i : ℕ} (hi : i≤ d) :
    putFieldCells base (a+i*(4*q+2)) w⊆jobKernelCells w base a d q :=
  (Finset.subset_insert ..).trans (Finset.subset_union_right.trans (job_dispatch_cells hi))

theorem seed_outside_field {a count width i j : ℕ} (hi : i< count) (out : j< a ∨ a+count*width≤ j) :
    ¬(a+i*width≤ j ∧ j< a+i*width+width) := by
  have endRow:=Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at endRow
  rcases out with x|x <;> omega

theorem seed_prefix_heap {w d base seeds frames jobs p q : ℕ} {c : Config w} {row : Fin d→ℕ×ℕ}
    (prefixOK : SeedPrefix c base seeds frames jobs q row d (d+1)) (regs : SeedInitRegs c d q base seeds frames jobs p d)
    (qAt : (c.mem 12).toNat=q) (pPos : 0< p) (fits : ∀ r,(row r).1< p ∧ (row r).2< p) :
    ProjectionJobHeap c d q base jobs frames p ⟨initWords (List.ofFn row),[]⟩ := by
  have frameList : (initWords (List.ofFn row)).1=List.ofFn (fun r=> initialProjectionFrame (row r)) := by
    simp [initWords,initialProjectionFrame,List.map_ofFn,Function.comp_def]
  refine ⟨⟨qAt,regs.depth,regs.word,regs.area,regs.stride,regs.jobBase,regs.frameBase,regs.modulus⟩,?_,?_,
    regs.zeroFst,regs.zeroSnd,by change (initWords _).1.length=d; rw [frameList,List.length_ofFn],?_,?_⟩
  · change FrameBankAt c base frames q (initWords _).1
    rw [frameList]
    intro i f found
    have live : i< d := by simpa using (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp found).1,List.getElem_ofFn] at found
    have eqF:=Option.some.inj found
    rw [←eqF]
    exact prefixOK.frameAt ⟨i,live⟩ live
  · apply (job_bank_image_iff _ _).mpr
    intro i hi j hj
    rw [prefixOK.jobAt i (by omega) j hj]
    simp [packedJobRecord,jobsAt,frameDigits]
  · change ∀ f∈(initWords _).1,f.Fits p
    rw [frameList]
    intro f member
    obtain ⟨r,rfl⟩:=List.mem_ofFn.mp member
    exact ⟨(fits r).1,(fits r).2,by change 0≤2; decide,pPos,pPos⟩
  · exact ⟨trivial,fun _=> by change 0≤2; decide,by simp⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedLoop_smaller_cap {w base off bound : ℕ} (smaller : off≤ bound) (lim : base+bound/w+1<2^w) :
    base+off/w+1<2^w := by have h : off/w≤ bound/w := Nat.div_le_div_right smaller; omega

private theorem lemma92ProjectionSeedLoop_address_le (origin width : ℕ) {i d : ℕ} (h : i≤ d) : origin+i*width≤ origin+d*width :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem lemma92ProjectionSeedLoop_seed_address_le (origin q : ℕ) {i d : ℕ} (h : i≤ d) : origin+q*(2*i)≤ origin+q*(2*d) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _

theorem seed_loop_guard {P : Program} {w d q base seeds frames jobs p loop done i : ℕ}
    (site : SeedLoopAt P loop done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=loop)
    (row : Fin d→ℕ×ℕ) (lim : SeedLimits w d q base seeds frames jobs p) (live : i≤ d)
    (reg : SeedInitRegs c d q base seeds frames jobs p i) (old : SeedPrefix c base seeds frames jobs q row i i) :
    ∃ b,SeedRun P ω base frames jobs d q c b ∧ b.pc=(if i< d then loop+37 else done) ∧
      SeedInitRegs b d q base seeds frames jobs p i ∧ (b.mem 12).toNat=q ∧ SeedPrefix b base seeds frames jobs q row i (i+1) := by
  let a:=run P ω c 31
  have small:=lemma92ProjectionSeedLoop_address_le jobs (4*q+2) live
  obtain ⟨atA,mask,ins,outs,coin,keep,writes⟩:=clear_projection_slot site.clear ω c pc reg.jobOffset reg.word reg.area reg.stride
    (by have:=lim.hw; omega) lim.wide (by have:=lim.safe; omega) (lemma92ProjectionSeedLoop_smaller_cap small lim.jobCap)
  have regA : SeedInitRegs a d q base seeds frames jobs p i := reg.transport lim.safe keep
  have oldA : SeedPrefix a base seeds frames jobs q row i (i+1) := old.clear live lim.seedJob lim.apart mask
  have trA : SeedRun P ω base frames jobs d q c a :=
    ⟨⟨31,rfl⟩,ins,outs,coin,(writes 31 le_rfl).trans (Finset.union_subset_union_right
      ((seed_field_within live).trans Finset.subset_union_left)),by
      intro j out; rw [mask,if_neg (seed_outside_field (Nat.lt_succ_of_le live) out.1)]⟩
  let n:=if i< d then 5 else 6
  let b:=run P ω a n
  obtain ⟨atB,regB,qB,inB,outB,coinB,keepB,chargeB⟩:=choose_projection_seed site.choose ω a atA regA lim.hw live (by have:=lim.count; omega)
  have bitsB:=seed_ram_bits lim.safe keepB
  have trB : SeedRun P ω base frames jobs d q a b :=
    ⟨⟨n,rfl⟩,inB,outB,coinB,chargeB.trans (Finset.union_subset_union_right seed_regs_within),fun j _=> bitsB j⟩
  exact ⟨b,trA.trans trB,atB,regB,qB,oldA.transfer bitsB⟩

theorem seed_loop_body {P : Program} {w d q base seeds frames jobs p loop done i : ℕ}
    (site : SeedLoopAt P loop done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=loop+37)
    (row : Fin d→ℕ×ℕ) (lim : SeedLimits w d q base seeds frames jobs p) (live : i< d)
    (fits : ∀ r,(row r).1< p ∧ (row r).2< p) (reg : SeedInitRegs c d q base seeds frames jobs p i)
    (qAt : (c.mem 12).toNat=q) (old : SeedPrefix c base seeds frames jobs q row i (i+1)) :
    ∃ b,SeedRun P ω base frames jobs d q c b ∧ b.pc=loop ∧
      SeedInitRegs b d q base seeds frames jobs p (i+1) ∧ SeedPrefix b base seeds frames jobs q row (i+1) (i+1) := by
  let r : Fin d := ⟨i,live⟩
  let a:=run P ω c 54
  obtain ⟨atA,mask,ins,outs,coin,keep,writes⟩:=initialize_projection_slot site.frameSlot ω c pc row r old.retained
    ((fits r).1.trans_le lim.pWidth) ((fits r).2.trans_le lim.pWidth) lim.hw lim.wide lim.safe reg.seedOffset reg.frameOffset
    qAt reg.word reg.area reg.stride (lemma92ProjectionSeedLoop_smaller_cap (lemma92ProjectionSeedLoop_seed_address_le seeds q live.le) lim.seedCap)
    (lemma92ProjectionSeedLoop_smaller_cap (lemma92ProjectionSeedLoop_address_le frames (4*q+2) live.le) lim.frameCap)
  have regA : SeedInitRegs a d q base seeds frames jobs p i := reg.transport lim.safe keep
  have oldA : SeedPrefix a base seeds frames jobs q row (i+1) (i+1) := old.setFrame live lim.seedFrame lim.apart mask
  have trA : SeedRun P ω base frames jobs d q c a :=
    ⟨⟨54,rfl⟩,ins,outs,coin,(writes 54 le_rfl).trans (Finset.union_subset_union_right
      ((seed_field_within live.le).trans Finset.subset_union_right)),by
      intro j out; rw [mask,if_neg (seed_outside_field live out.2)]⟩
  let b:=run P ω a 9
  obtain ⟨atB,regB,inB,outB,coinB,keepB,chargeB⟩:=advance_projection_seed site.next ω a atA regA lim.hw
    (by have:=lim.count; omega) ((lemma92ProjectionSeedLoop_seed_address_le seeds q live).trans_lt lim.seedEnd)
    ((lemma92ProjectionSeedLoop_address_le frames (4*q+2) live).trans_lt lim.frameEnd) ((lemma92ProjectionSeedLoop_address_le jobs (4*q+2) live).trans_lt lim.jobEnd)
  have bitsB:=seed_ram_bits lim.safe keepB
  have trB : SeedRun P ω base frames jobs d q a b :=
    ⟨⟨9,rfl⟩,inB,outB,coinB,chargeB.trans (Finset.union_subset_union_right seed_regs_within),fun j _=> bitsB j⟩
  exact ⟨b,trA.trans trB,atB,regB,oldA.transfer bitsB⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedRAM_initialize_seed_suffix {P : Program} {w d q base seeds frames jobs p loop done : ℕ}
    (site : SeedLoopAt P loop done) (ω : ℕ→BitVec w) (row : Fin d→ℕ×ℕ)
    (lim : SeedLimits w d q base seeds frames jobs p) (fits : ∀ r,(row r).1< p ∧ (row r).2< p) :
    ∀ n i,n+i=d → ∀ c : Config w,c.pc=loop → SeedInitRegs c d q base seeds frames jobs p i →
      SeedPrefix c base seeds frames jobs q row i i →
      ∃ e,SeedRun P ω base frames jobs d q c e ∧ e.pc=done ∧
        ProjectionJobHeap e d q base jobs frames p ⟨initWords (List.ofFn row),[]⟩ := by
  intro n
  induction n with
  | zero =>
    intro i hi c pc regs old
    have eq : i=d := by omega
    subst i
    obtain ⟨b,tr,loc,reg,qAt,image⟩:=seed_loop_guard site ω c pc row lim le_rfl regs old
    exact ⟨b,tr,by simpa using loc,seed_prefix_heap image reg qAt lim.pPos fits⟩
  | succ n ih =>
    intro i hi c pc regs old
    have live : i< d := by omega
    obtain ⟨b,guard,loc,reg,qAt,image⟩:=seed_loop_guard site ω c pc row lim live.le regs old
    obtain ⟨z,body,loopback,next,updated⟩:=seed_loop_body site ω b (by simpa only [if_pos live] using loc)
      row lim live fits reg qAt image
    obtain ⟨e,rest,doneAt,heap⟩:=ih (i+1) (by omega) z loopback next updated
    exact ⟨e,(guard.trans body).trans rest,doneAt,heap⟩

theorem run_projection_seed_init {P : Program} {w d q base seeds frames jobs p entry done : ℕ}
    (site : ProjectionSeedInitAt P entry done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (row : Fin d→ℕ×ℕ) (lim : SeedLimits w d q base seeds frames jobs p) (fits : ∀ r,(row r).1< p ∧ (row r).2< p)
    (image : ProjectionSeedsAt c base seeds q row) (args : JobLoopRegs c d q base jobs frames p)
    (seedBase : (c.mem 24).toNat=seeds) :
    ∃ t,let e:=run P ω c t
      e.pc=done ∧ ProjectionJobHeap e d q base jobs frames p ⟨initWords (List.ofFn row),[]⟩ ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      (∀ j,OutsideSeedBanks d q frames jobs j → readBit e.mem base j=readBit c.mem base j) ∧
      ∀ s≤ t,(run P ω c s).written⊆c.written∪SeedCells w base jobs frames d q := by
  let a:=run P ω c 6
  obtain ⟨atA,reg,ins,outs,coin,keep,used⟩:=begin_projection_seed site ω c pc args seedBase
  have bits:=seed_ram_bits lim.safe keep
  have beginAt : SeedRun P ω base frames jobs d q c a :=
    ⟨⟨6,rfl⟩,ins,outs,coin,used.trans (Finset.union_subset_union_right seed_regs_within),fun j _=> bits j⟩
  have prior : SeedPrefix c base seeds frames jobs q row 0 0 := ⟨image,by intros; omega,by intros; omega⟩
  obtain ⟨e,rest,loc,heap⟩:=lemma92ProjectionSeedRAM_initialize_seed_suffix site.loop ω row lim fits d 0 (Nat.add_zero d) a atA reg (prior.transfer bits)
  have total:=beginAt.trans rest
  obtain ⟨t,rfl⟩:=total.reaches
  exact ⟨t,loc,heap,total.input,total.output,total.coin,total.outside,fun s hs=>(run_written_mono P ω c hs).trans total.charge⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedRecord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem seed_image_of_callback {w base off L b cap u c R tail : ℕ} (a : Config w)
    (st : CountedFieldState (HSeed L b) u c R) (enough : hashQ b*(2*hashRounds L b)≤ cap)
    (im : HeaderImage a base off (countedCallbackFields (h:=cap) counterRecordSeed tail st)) :
    ProjectionSeedsAt a base off (hashQ b) (counterSeedRow st.1) := by
  simp only [countedCallbackFields,counterRecordPrefix,List.append_assoc] at im
  have head := ((header_image_append_iff a _ _).mp im).1
  intro j hi
  have bit : j< cap := hi.trans_le enough
  have eqn:=head j (by simpa using bit)
  simpa only [List.getElem?_eq_getElem (by simpa using bit : j<(List.ofFn (counterRecordSeed (cap:=cap) st.1)).length),
    List.getElem_ofFn,Option.getD_some,counterRecordSeed] using eqn

theorem seed_row_modulus {L b : ℕ} (s : HSeed L b) (r : Fin (hashRounds L b)) :
    (counterSeedRow s r).1< hashPrime b ∧ (counterSeedRow s r).2< hashPrime b :=
  ⟨ZMod.val_lt _,ZMod.val_lt _⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedFramed -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem run_projection_seed_init_framed {P : Program} {w d q base seeds frames jobs p entry done : ℕ}
    (site : ProjectionSeedInitAt P entry done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (row : Fin d→ℕ×ℕ) (lim : SeedLimits w d q base seeds frames jobs p) (fits : ∀ r,(row r).1< p ∧ (row r).2< p)
    (image : ProjectionSeedsAt c base seeds q row) (args : JobLoopRegs c d q base jobs frames p)
    (seedBase : (c.mem 24).toNat=seeds) :
    let region:=SeedCells w base jobs frames d q
    ∃ t,let e:=run P ω c t
      e.pc=done ∧ ProjectionJobHeap e d q base jobs frames p ⟨initWords (List.ofFn row),[]⟩ ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      (∀ j,OutsideSeedBanks d q frames jobs j → readBit e.mem base j=readBit c.mem base j) ∧
      ∀ s≤ t,(run P ω c s).written⊆c.written∪region ∧ (∀ j∉region,(run P ω c s).mem j=c.mem j) ∧
        spaceBits w (run P ω c s)≤ spaceBits w c+2*(d*(4*q+2))+82*w := by
  intro region
  let clean:Config w:={c with written:=∅}
  have restore : withPriorWrites c.written clean=c := by simp [withPriorWrites,clean]
  have replay (u : ℕ) : run P ω c u=withPriorWrites c.written (run P ω clean u) := by
    conv_lhs => rw [←restore]
    exact run_prior P ω _ _ _
  obtain ⟨n,doneAt,heap,ins,outs,coins,high,used⟩:=run_projection_seed_init site ω clean pc row lim fits image
    ⟨args.shift,args.depth,args.word,args.area,args.stride,args.originAt,args.framesAt,args.modulus⟩ seedBase
  refine ⟨n,?_⟩
  dsimp only
  rw [replay n]
  refine ⟨doneAt,⟨⟨heap.regs.shift,heap.regs.depth,heap.regs.word,heap.regs.area,heap.regs.stride,heap.regs.originAt,heap.regs.framesAt,heap.regs.modulus⟩,
     heap.frameBank,heap.jobBank,heap.first,heap.second,heap.length,heap.fits,heap.invariant⟩,
    ins,outs,coins,high,?_⟩
  intro s hs
  have actual : (run P ω clean s).written⊆region := by simpa [clean] using used s hs
  have charge : (run P ω c s).written⊆c.written∪region := by
    rw [replay]
    exact Finset.union_subset (actual.trans Finset.subset_union_right) Finset.subset_union_left
  refine ⟨charge,?_,projection_push_space (by have:=lim.hw; omega) charge⟩
  intro j away; rw [replay]
  exact run_mem_of_unwritten P ω clean s j (fun h=> away (actual h))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedLayout -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem seed_limits_for_payload {w d q base seeds cap p : ℕ}
    (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base) (pPos : 0< p) (pWidth : p≤2^q)
    (seedFits : q*(2*d)≤ cap) (workFits : d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ cap)
    (endFits : seeds+cap+cap<2^w) (heapFits : base+(seeds+cap+cap)/w+1<2^w) :
    SeedLimits w d q base seeds (seeds+cap) (seeds+cap+(d*(4*q+2)+4*q)) p := by
  let width:=4*q+2
  have stride : 2≤ width := by dsimp [width]; omega
  have countBound:=Nat.mul_le_mul_left (d+1) stride
  rw [Nat.mul_comm (d+1) 2] at countBound
  change d*width+4*q+(d+1)*width≤ cap at workFits
  dsimp only [width] at countBound workFits
  have finalJob : d*(4*q+2)≤(d+1)*(4*q+2) := Nat.mul_le_mul_right _ (Nat.le_succ d)
  have address (j : ℕ) (hi : j≤ seeds+cap+cap) : base+j/w+1<2^w := by
    have leq : j/w≤(seeds+cap+cap)/w := Nat.div_le_div_right hi
    omega
  refine ⟨hw,wide,safe,by omega,by omega,?_,?_,address _ (by omega),?_,?_,Or.inl ?_,Or.inl ?_,Or.inl ?_,pPos,pWidth⟩
  all_goals first
    | apply address; omega
    | omega

theorem run_projection_callback_init {P : Program} {w L b base seeds cap u c R tail entry done : ℕ}
    (site : ProjectionSeedInitAt P entry done) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (st : CountedFieldState (HSeed L b) u c R)
    (im : HeaderImage a base seeds (countedCallbackFields (h:=cap) counterRecordSeed tail st))
    (ordinary : 4≤ b) (hw : 3≤ w) (wide : 4*hashQ b+2≤ w) (safe : 38≤ base)
    (seedFits : hashQ b*(2*hashRounds L b)≤ cap)
    (workFits : hashRounds L b*(4*hashQ b+2)+4*hashQ b+(hashRounds L b+1)*(4*hashQ b+2)≤ cap)
    (endFits : seeds+cap+cap<2^w) (heapFits : base+(seeds+cap+cap)/w+1<2^w)
    (seedBase : (a.mem 24).toNat=seeds) :
    let d:=hashRounds L b
    let q:=hashQ b
    let frames:=seeds+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    let region:=SeedCells w base jobs frames d q
    JobLoopRegs a d q base jobs frames (hashPrime b) →
    ∃ t,let e:=run P ω a t
      e.pc=done ∧ ProjectionJobHeap e d q base jobs frames (hashPrime b) ⟨initWords (List.ofFn (counterSeedRow st.1)),[]⟩ ∧
      e.input=a.input ∧ e.output=a.output ∧ e.coinPos=a.coinPos ∧
      (∀ j,OutsideSeedBanks d q frames jobs j → readBit e.mem base j=readBit a.mem base j) ∧
      ∀ s≤ t,(run P ω a s).written⊆a.written∪region ∧ (∀ j∉region,(run P ω a s).mem j=a.mem j) ∧
        spaceBits w (run P ω a s)≤ spaceBits w a+2*(d*(4*q+2))+82*w := by
  intro d q frames jobs region args
  exact run_projection_seed_init_framed site ω a pc (counterSeedRow st.1)
    (seed_limits_for_payload hw wide safe (hashPrime_prime b).pos (prime_interval b ordinary).2 seedFits workFits endFits heapFits)
    (seed_row_modulus st.1) (seed_image_of_callback a st seedFits im) args seedBase

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem run_counted_group_start {P : Program} {w L b base seeds cap u c R tail entry : ℕ}
    (site : ProjectionGroupStartAt P entry) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (st : CountedFieldState (HSeed L b) u c R)
    (im : HeaderImage a base seeds (countedCallbackFields (h:=cap) counterRecordSeed tail st))
    (ordinary : 4 ≤ b) (wide : 4*hashQ b+2 ≤ w) (safe : 58 ≤ base)
    (seedFits : hashQ b*(2*hashRounds L b) ≤ cap)
    (workFits : hashRounds L b*(4*hashQ b+2)+4*hashQ b+(hashRounds L b+1)*(4*hashQ b+2) ≤ cap)
    (endFits : seeds+cap+cap < 2^w) (heapFits : base+(seeds+cap+cap)/w+1 < 2^w)
    (seedBase : (a.mem 24).toNat=seeds) :
    let d:=hashRounds L b
    let q:=hashQ b
    let frames:=seeds+cap
    let offset:=frames+d*(4*q+2)
    let jobs:=frames+(d*(4*q+2)+4*q)
    let row:=(List.ofFn st.1).map (fun z=>(z.1.val,z.2.val))
    let region:=SeedCells w base jobs frames d q∪regCells emptyParserOps∪pauseLabelCells base offset w
    JobLoopRegs a d q base jobs frames (hashPrime b) →
    ∃ t,let z:=run P ω a t
      z.pc=entry+149 ∧ SavedProjectionAt z d b base jobs frames ((0,0),initWords row) ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j < frames ∨ jobs+(d+1)*(4*q+2) ≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ j∉region,z.mem j=a.mem j) ∧ ∀ h ≤ t,(run P ω a h).written ⊆ a.written∪region := by
  intro d q frames offset jobs row region args
  have qq : 2 ≤ q := by dsimp [q,hashQ]; omega
  have hw : 3 ≤ w := by change 4*q+2 ≤ w at wide; omega
  have sl:=seed_limits_for_payload hw wide (by omega : 38 ≤ base) (hashPrime_prime b).pos
    (prime_interval b ordinary).2 seedFits workFits endFits heapFits
  have mul : hashPrime b*hashPrime b ≤ 2^w := calc
    _ ≤ 2^q*2^q := Nat.mul_le_mul (prime_interval b ordinary).2 (prime_interval b ordinary).2
    _ = 2^(q+q) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change 4*q+2 ≤ w at wide; omega)
  have limits : ProjectionLimits w d b base jobs frames :=
    ⟨sl.apart,ordinary,wide,by omega,mul,sl.count,sl.jobEnd,sl.jobCap,sl.frameEnd,sl.frameCap⟩
  obtain ⟨n,loc,heap,inE,outE,coinE,saved,used⟩:=run_projection_callback_init site.seed ω a pc st im
    ordinary hw wide (by omega) seedFits workFits endFits heapFits seedBase args
  let e:=run P ω a n
  let f:=run P ω e 2
  have place : ∀ j < emptyParserOps.length,P[e.pc+j]?=emptyParserOps[j]?.map Assignment.instr := by
    intro j hj
    rw [show e.pc=entry+106 from loc]; exact site.empty j hj
  obtain ⟨atF,mem,inF,outF,coinF,wrote⟩:=reg_circuit P ω emptyParserOps e place
  change f.mem=regEval emptyParserOps e.mem at mem
  have preserved (j : ℕ) (outside : j∉regCells emptyParserOps) : f.mem j=e.mem j := by
    rw [mem]; exact regEval_preserves _ _ _ outside
  have other (j : ℕ) (lo : j ≠ 50) (hi : j ≠ 51) : f.mem j=e.mem j :=
    preserved j (by simp [emptyParserOps,regCells,lo,hi])
  have bits (j : ℕ) : readBit f.mem base j=readBit e.mem base j := by
    have high:=safe.trans (Nat.le_add_right base (j/w))
    unfold readBit
    rw [other _ (by omega) (by omega)]
  have rowEq : row=List.ofFn (counterSeedRow st.1) := by rw [show row=(List.ofFn st.1).map (fun z=>(z.1.val,z.2.val)) from rfl,List.map_ofFn]; rfl
  have init : ProjectionParserAt f d b base jobs frames ((0,0),initWords row) := by
    refine ⟨?_,?_,?_,by change 0 < q-1; omega,show 0 < (2:ℕ)^0 by decide⟩
    · rw [rowEq]
      exact heap.of_saved (fun j hj _ => other _ (by omega) (by omega)) bits
    · rw [mem]; simp [emptyParserOps,regEval,RegOp.eval,Assignment.apply]
    · rw [mem]; simp [emptyParserOps,regEval,RegOp.eval,Assignment.apply]
  have atF' : f.pc=entry+108 := atF.trans (congrArg (·+2) loc)
  have gap : frames+d*(4*q+2)+4*q ≤ jobs := by dsimp [jobs]; omega
  obtain ⟨atZ,state,inZ,outZ,coinZ,frameZ,keepZ,wrZ⟩:=pause_projection_label site.pause ω f atF'
    ((0,0),initWords row) init limits safe gap (Nat.two_pow_pos q) (Nat.two_pow_pos q)
  have mid : f.written⊆a.written∪region := by
    change f.written=e.written∪regCells emptyParserOps at wrote
    rw [wrote]
    refine Finset.union_subset ((used n le_rfl).1.trans (Finset.union_subset_union_right ?_)) ?_
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right
  have total : run P ω a (n+2+41)=run P ω f 41 := by rw [run_add,run_add P ω a n 2]
  refine ⟨n+2+41,?_⟩
  dsimp only
  rw [total]
  refine ⟨atZ,state,inZ.trans (inF.trans inE),outZ.trans (outF.trans outE),coinZ.trans (coinF.trans coinE),?_,?_,?_⟩
  · intro j away
    have endAt : offset+4*q=jobs := by dsimp [offset,jobs]; omega
    have high : jobs ≤ jobs+(d+1)*(4*q+2) := Nat.le_add_right .. 
    have left : frames ≤ offset := Nat.le_add_right ..
    have outside : OutsideSeedBanks d q frames jobs j := by
      change (j < jobs ∨ jobs+(d+1)*(4*q+2) ≤ j) ∧ (j < frames ∨ offset ≤ j)
      constructor <;> omega
    exact (frameZ j (by change j < offset ∨ offset+4*q ≤ j; omega)).trans ((bits j).trans (saved j outside))
  · intro j hj
    simp only [region,Finset.mem_union,not_or] at hj
    exact (keepZ j hj.2).trans ((preserved j hj.1.2).trans ((used n le_rfl).2.1 j hj.1.1))
  · intro h hh
    have bound:=(wrZ 41 le_rfl).trans (Finset.union_subset mid (Finset.subset_union_right.trans Finset.subset_union_right))
    exact (run_written_mono P ω a hh).trans (total ▸ bound)

end ExactPatternStream.HashProof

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

theorem group_start_register {w base jobs frames d q j : ℕ} (lo : 38 ≤ j) (hi : j < base)
    (h50 : j ≠ 50) (h51 : j ≠ 51) : j∉groupStartCells w base jobs frames d q := by
  intro mem
  have inside:=group_start_cells w base jobs frames d q mem
  simp only [Finset.mem_insert,h50,h51,false_or] at inside
  exact caller_outside_projection lo hi inside

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFirst -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

private theorem lemma92ProjectionGroupFirst_below_bit {w base reg : ℕ} (c : Config w) (v : BitVec w) (away : reg < base) (j : ℕ) :
    readBit (c.assign reg v).mem base j=readBit c.mem base j := by
  have distant : base+j/w ≠ reg := (away.trans_le (Nat.le_add_right ..)).ne'
  unfold readBit
  rw [show (c.assign reg v).mem (base+j/w)=c.mem (base+j/w) from
    Function.update_of_ne distant ..]

theorem start_on_first_callback {P : Program} {w L b base seeds cap u c R tail entry : ℕ}
    (site : ProjectionGroupFirstAt P entry) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (st : CountedFieldState (HSeed L b) u c R)
    (im : HeaderImage a base seeds (countedCallbackFields (h:=cap) counterRecordSeed tail st))
    (ordinary : 4 ≤ b) (wide : 4*hashQ b+2 ≤ w) (safe : 58 ≤ base)
    (seedFits : hashQ b*(2*hashRounds L b) ≤ cap)
    (workFits : hashRounds L b*(4*hashQ b+2)+4*hashQ b+(hashRounds L b+1)*(4*hashQ b+2) ≤ cap)
    (endFits : seeds+cap+cap < 2^w) (heapFits : base+(seeds+cap+cap)/w+1 < 2^w)
    (seedBase : (a.mem 24).toNat=seeds) :
    let d:=hashRounds L b
    let q:=hashQ b
    let frames:=seeds+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    let row:=(List.ofFn st.1).map (fun z=>(z.1.val,z.2.val))
    let region:=insert 37 (insert 56 (groupStartCells w base jobs frames d q))
    JobLoopRegs a d q base jobs frames (hashPrime b) →
    ∃ t,let z:=run P ω a t
      z.pc=entry+151 ∧ SavedProjectionAt z d b base jobs frames ((0,0),initWords row) ∧
      z.mem 37=a.mem 37 ∧ z.mem 45=a.mem 45 ∧ z.mem 46=a.mem 46 ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j < frames ∨ jobs+(d+1)*(4*q+2) ≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ j∉region,z.mem j=a.mem j) ∧ ∀ h ≤ t,(run P ω a h).written ⊆ a.written∪region := by
  intro d q frames jobs row region args
  let e:=a.assign 56 (a.mem 37)
  have eRun : run P ω a 1=e := by change step P ω a=_; simp [step,pc,site.save,e]
  have ePc : e.pc=entry+1 := congrArg (·+1) pc
  have old (j : ℕ) (neq : j ≠ 56) : e.mem j=a.mem j := Function.update_of_ne neq .. 
  have ebits (j : ℕ) : readBit e.mem base j=readBit a.mem base j := lemma92ProjectionGroupFirst_below_bit _ _ (by omega) j
  have ereg (j : ℕ) (h : j ≠ 56) := congrArg BitVec.toNat (old j h)
  have er : JobLoopRegs e d q base jobs frames (hashPrime b) :=
    ⟨(ereg 12 (by decide)).trans args.shift,(ereg 17 (by decide)).trans args.depth,
     (ereg 21 (by decide)).trans args.word,(ereg 22 (by decide)).trans args.area,
     (ereg 23 (by decide)).trans args.stride,(ereg 30 (by decide)).trans args.originAt,
     (ereg 31 (by decide)).trans args.framesAt,(ereg 32 (by decide)).trans args.modulus⟩
  have img : HeaderImage e base seeds (countedCallbackFields (h:=cap) counterRecordSeed tail st) :=
    fun j hj=>(ebits _).trans (im j hj)
  obtain ⟨n,loc,saved,ins,outs,coins,bits,stay,wr⟩:=run_counted_group_start site.start ω e ePc st img ordinary wide safe
    seedFits workFits endFits heapFits ((ereg 24 (by decide)).trans seedBase) er
  let f:=run P ω e n
  let z:=f.assign 37 (f.mem 56)
  have fPc : f.pc=entry+150 := loc
  have zRun : step P ω f=z := by simp [step,fPc,site.restore,z]
  have zMem (j : ℕ) (h : j ≠ 37) : z.mem j=f.mem j := Function.update_of_ne h ..
  have zBits (j : ℕ) : readBit z.mem base j=readBit f.mem base j := lemma92ProjectionGroupFirst_below_bit _ _ (by omega) j
  have zReg (j : ℕ) (h : j ≠ 37) := congrArg BitVec.toNat (zMem j h)
  have r:=saved.regs
  have reg : JobLoopRegs z d q base jobs frames (hashPrime b) :=
    ⟨(zReg 12 (by decide)).trans r.shift,(zReg 17 (by decide)).trans r.depth,
     (zReg 21 (by decide)).trans r.word,(zReg 22 (by decide)).trans r.area,
     (zReg 23 (by decide)).trans r.stride,(zReg 30 (by decide)).trans r.originAt,
     (zReg 31 (by decide)).trans r.framesAt,(zReg 32 (by decide)).trans r.modulus⟩
  have state : SavedProjectionAt z d b base jobs frames ((0,0),initWords row) :=
    ⟨reg,fun j fr hf t ht=>(zBits _).trans (saved.frameBank j fr hf t ht),
     fun j hj=>(zBits _).trans (saved.jobBank j hj),saved.length,saved.fits,saved.first,saved.second,
     saved.countBound,saved.valueBound,fun j hj=>(zBits _).trans (saved.controls.1 j hj),trivial⟩
  have stable (j : ℕ) (lo : 38 ≤ j) (hi : j < base) (n50 : j ≠ 50) (n51 : j ≠ 51) :
      f.mem j=e.mem j := stay j (group_start_register lo hi n50 n51)
  have payload : z.mem 37=a.mem 37 := by
    change Function.update f.mem 37 (f.mem 56) 37=_
    rw [Function.update_self,stable 56 (by decide) (by omega) (by decide) (by decide)]
    change (Function.update a.mem 56 (a.mem 37)) 56=a.mem 37
    rw [Function.update_self]
  have widths (j : ℕ) (lo : 45 ≤ j) (hi : j ≤ 46) : z.mem j=a.mem j :=
    (zMem j (by omega)).trans ((stable j (by omega) (by omega) (by omega) (by omega)).trans (old j (by omega)))
  have total : run P ω a (1+n+1)=z := by
    rw [run_succ,run_add P ω a 1 n,eRun]
    exact zRun
  refine ⟨1+n+1,?_⟩
  dsimp only
  rw [total]
  refine ⟨congrArg (·+1) fPc,state,payload,widths 45 le_rfl (by decide),widths 46 (by decide) le_rfl,
    ins,outs,coins,fun j hj=>(zBits j).trans ((bits j hj).trans (ebits j)),?_,?_⟩
  · intro j hj
    simp only [region,Finset.mem_insert,not_or] at hj
    exact (zMem j hj.1).trans ((stay j hj.2.2).trans (old j hj.2.1))
  · intro h hh
    have fin : z.written⊆a.written∪region := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|inside
      · exact Finset.mem_union_right _ (Finset.mem_insert_self ..)
      rcases Finset.mem_union.mp (wr n le_rfl inside) with prior|touched
      · rcases Finset.mem_insert.mp prior with rfl|before
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        · exact Finset.mem_union_left _ before
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem touched))
    exact (run_written_mono P ω a hh).trans (total ▸ fin)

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

theorem counted_group_space {w b base jobs frames d : ℕ} {c z : Config w} (hw : 0 < w)
    (used : z.written⊆c.written∪countedGroupCells w b base jobs frames d) :
    spaceBits w z ≤ spaceBits w c+2*(d*(4*hashQ b+2))+142*w := by
  let extra:=c.written∪Finset.range 60
  let e:Config w:={c with written:=extra}
  have enlarged : z.written⊆e.written∪SeedCells w base jobs frames d (hashQ b) := by
    intro j hj
    rcases Finset.mem_union.mp (used hj) with prior|now
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ prior)
    rcases Finset.mem_union.mp now with fixed|heap
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ fixed)
    · exact Finset.mem_union_right _ heap
  have est:=projection_push_space hw enlarged
  have num : extra.card ≤ c.written.card+60 := by simpa only [Finset.card_range] using Finset.card_union_le c.written (Finset.range 60)
  have step:=Nat.mul_le_mul_left w num
  rw [Nat.mul_add] at step
  change spaceBits w z ≤ w*extra.card+_+_ at est
  dsimp [spaceBits] at est ⊢
  omega

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupHeader -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

theorem set_counted_group_header {P : Program} {w b c bits : ℕ} (ω : ℕ→BitVec w) (a : Config w)
    (site : ∀ j < groupHeaderOps.length,P[a.pc+j]?=groupHeaderOps[j]?.map Assignment.instr)
    (scale : a.mem 34=BitVec.ofNat w (340*b)) (counter : a.mem 12=BitVec.ofNat w c)
    (labelSize : (a.mem 36).toNat=bits) (pos : 0 < b)
    (noWrap : 340*b < 2^w) (nFit : c+2 < 2^w) :
    let z:=run P ω a 15
    z.pc=a.pc+15 ∧ (z.mem 45).toNat=b ∧ (z.mem 46).toNat=bits ∧ (z.mem 58).toNat=c+2 ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j∉regCells groupHeaderOps,z.mem j=a.mem j) ∧
      ∀ j ≤ 15,(run P ω a j).written⊆a.written∪regCells groupHeaderOps := by
  intro z
  obtain ⟨pc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω groupHeaderOps a site
  change z.mem=regEval groupHeaderOps a.mem at mem
  have small : 340 < 2^w := (Nat.le_mul_of_pos_right _ pos).trans_lt noWrap
  have exactReg : z.mem 45=a.mem 34 / BitVec.ofNat w 340 ∧ z.mem 46=a.mem 36 ∧
      z.mem 58=a.mem 12+BitVec.ofNat w 2 := by
    rw [mem]
    simp only [groupHeaderOps,regEval,Assignment.apply,List.foldl_cons,List.foldl_nil,RegOp.eval,
      Function.update_self,Function.update_of_ne (by decide : (46:ℕ) ≠ 58)]
    simp [groupHeaderOps,regEval,Assignment.apply,RegOp.eval,←BitVec.ofNat_add,
      show (1:BitVec w)=BitVec.ofNat w 1 from rfl]
  refine ⟨pc,?_,(congrArg BitVec.toNat exactReg.2.1).trans labelSize,?_,ins,outs,coins,?_,?_⟩
  · rw [exactReg.1,BitVec.toNat_udiv,scale,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
       Nat.mod_eq_of_lt noWrap,Nat.mod_eq_of_lt small,Nat.mul_div_cancel_left _ (by decide)]
  · rw [exactReg.2.2,counter,←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt nFit]
  · intro j hj
    rw [mem]
    exact regEval_preserves _ _ _ hj
  · intro j hj
    exact (run_written_mono P ω a hj).trans (by rw [show z.written=a.written∪regCells groupHeaderOps from writes])

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedScanArgs -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

theorem PreparedHashArgs.saved {w b base seeds cap bits : ℕ} {a z : Config w} {label : BitVec w}
    (h : PreparedHashArgs a b base seeds cap bits label) (keep : ∀ j,7≤ j → z.mem j=a.mem j) :
    PreparedHashArgs z b base seeds cap bits label := by
  have num (j : ℕ) (hi : 7≤ j) := congrArg BitVec.toNat (keep j hi)
  exact ⟨(num 21 (by decide)).trans h.word,(num 22 (by decide)).trans h.heap,(num 24 (by decide)).trans h.seed,
    (num 31 (by decide)).trans h.frames,(num 32 (by decide)).trans h.modulus,(num 45 (by decide)).trans h.hashSize,
    (num 46 (by decide)).trans h.labelSize,(num 50 (by decide)).trans h.countZero,(num 51 (by decide)).trans h.valueZero,
    (keep 56 (by decide)).trans h.labelAt,(num 57 (by decide)).trans h.left⟩

theorem prepare_scanned_hash {P : Program} {w σ m i c base start bits : ℕ} (ω : ℕ→BitVec w) (a : Config w)
    (placed : ∀ j<19,P[a.pc+j]?=scanSeedArgs[j]?.map Assignment.instr) (args : ScannedHashArgs a σ m i c base start bits)
    (hw : 3≤ w) (room : start+2*countHashBits σ m i c<2^w) (lenFit : (c+2)*bits<2^w) :
    let z:=run P ω a 19
    z.pc=a.pc+19 ∧ (z.mem 0).toNat=(c+2)*bits ∧ (z.mem 2).toNat=hashB σ m ∧
    PreparedHashArgs z (hashB σ m) base start (countHashBits σ m i c) bits (a.mem 37) ∧
    z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧ (∀ j,58≤ j → z.mem j=a.mem j) ∧
    z.written⊆a.written∪Finset.range 58 := by
  let z:=run P ω a 19
  obtain ⟨loc,mem,ins,outs,coin,writes⟩:=reg_circuit P ω scanSeedArgs a placed
  change z.mem=regEval scanSeedArgs a.mem at mem
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have origin : (a.mem 1).toNat=start := by rw [args.pointer,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have factor : (a.mem 34*((a.mem 10+a.mem 10+a.mem 10)+a.mem 35)).toNat=2*countHashBits σ m i c := by
    rw [args.scale,args.root,args.depth,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_mul,BitVec.toNat_ofNat]
    have eqn : 340*hashB σ m*(Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0))=
      2*countHashBits σ m i c := by unfold countHashBits; ring
    rw [eqn,Nat.mod_eq_of_lt (by omega)]
  have halved : ((a.mem 34*((a.mem 10+a.mem 10+a.mem 10)+a.mem 35)) >>> (1:BitVec w).toNat).toNat=countHashBits σ m i c := by
    rw [BitVec.toNat_ushiftRight,one,factor,Nat.shiftRight_eq_div_pow]; omega
  have frames : (a.mem 1+((a.mem 34*((a.mem 10+a.mem 10+a.mem 10)+a.mem 35)) >>> (1:BitVec w).toNat)).toNat=start+countHashBits σ m i c := by
    rw [BitVec.toNat_add,origin,halved,Nat.mod_eq_of_lt (by omega)]
  have bitsWord : a.mem 36=BitVec.ofNat w bits := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,←args.labelSize,Nat.mod_eq_of_lt (a.mem 36).isLt]
  have lenCalc : ((a.mem 12+((1:BitVec w)+1))*a.mem 36).toNat=(c+2)*bits := by
    rw [args.count,bitsWord]
    change ((BitVec.ofNat w c+(BitVec.ofNat w 1+BitVec.ofNat w 1))*BitVec.ofNat w bits).toNat=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lenFit]
  dsimp only
  refine ⟨loc,?_,?_,?_,ins,outs,coin,?_,?_⟩
  · change (z.mem 0).toNat=_; rw [mem]; exact lenCalc
  · change (z.mem 2).toNat=_; rw [mem]; simpa [scanSeedArgs,regEval,Assignment.apply,RegOp.eval] using args.hashSize
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (first | change (z.mem _).toNat=_ | change z.mem _=_) <;> rw [mem] <;>
      simp [scanSeedArgs,regEval,Assignment.apply,RegOp.eval,args.word,args.heap,origin,args.hashPrimeAt,args.hashSize,args.labelSize]
    simpa [origin] using frames
  · intro j hi
    change z.mem j=_
    rw [mem]; apply regEval_preserves
    exact fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp ((by decide : regCells scanSeedArgs⊆Finset.range 58) h))
  · change (run P ω a scanSeedArgs.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right (by decide : regCells scanSeedArgs⊆Finset.range 58)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFromScan -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

theorem prepare_group_from_scanner {P : Program} {w σ m i c base start : ℕ}
    (ω : ℕ→BitVec w) (a : Config w) (site : ∀ j < 34,P[a.pc+j]?=scannedGroupCode[j]?)
    (ptr : a.mem 1=BitVec.ofNat w start) (word : (a.mem 2).toNat=w) (area : (a.mem 3).toNat=base)
    (depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2))) (counter : a.mem 12=BitVec.ofNat w c)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)) (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (level : (a.mem 36).toNat=levelBits σ m i) (prime : (a.mem 32).toNat=hashPrime (hashB σ m))
    (nonempty : 1 ≤ σ) (bPos : 0 < hashB σ m) (room : start+2*countHashBits σ m i c < 2^w)
    (lenFit : (c+2)*levelBits σ m i < 2^w) :
    let z:=run P ω a 34
    z.pc=a.pc+34 ∧ (z.mem 0).toNat=(c+2)*levelBits σ m i ∧ (z.mem 2).toNat=hashB σ m ∧
      PreparedHashArgs z (hashB σ m) base start (countHashBits σ m i c) (levelBits σ m i) (a.mem 37) ∧
      (z.mem 58).toNat=c+2 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,59 ≤ j → z.mem j=a.mem j) ∧ ∀ h ≤ 34,(run P ω a h).written⊆a.written∪Finset.range 59 := by
  intro z
  have size : 2 ≤ levelBits σ m i := by
    by_cases leaf : i=0
    · simp only [levelBits,if_pos leaf]
      exact (show 2 ≤ Nat.clog 2 3 by decide).trans (Nat.clog_mono_right 2 (by omega))
    · simp only [levelBits,if_neg leaf];omega
  have signed : 2*(c+2) < 2^w := by
    simpa only [Nat.mul_comm 2] using (Nat.mul_le_mul_left (c+2) size).trans_lt lenFit
  let b:=hashB σ m
  have dPos : 0 < Nat.clog 2 (c+2) := Nat.clog_pos (by decide) (by omega)
  have mag : 340*b ≤ 2*countHashBits σ m i c := by
    have h : 1 ≤ 3*Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0) := by omega
    have x:=Nat.mul_le_mul_left (170*b) h
    rw [Nat.mul_one] at x
    change 340*b ≤ 2*(170*b*(3*Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0)))
    omega
  have cap : 340*b < 2^w := mag.trans_lt ((Nat.le_add_left ..).trans_lt room)
  have hw : 3 ≤ w := by
    have maxSize:= (Nat.le_mul_of_pos_right 340 bPos).trans_lt cap
    by_contra! small
    have bound:=Nat.pow_le_pow_right (n:=2) (by decide) (show w ≤ 2 by omega)
    omega
  let e:=run P ω a 15
  have placed : ∀ j < groupHeaderOps.length,P[a.pc+j]?=groupHeaderOps[j]?.map Assignment.instr := by
    intro j hj
    change j < 15 at hj
    rw [site j (by omega),scannedGroupCode,List.getElem?_append_left (by change j < 15;exact hj),
      List.getElem?_map]
  obtain ⟨pc,hash,_,num,ins,outs,coins,keep,used⟩:=set_counted_group_header ω a placed scale counter level bPos cap (by omega)
  have val (j : ℕ) (h : j∉regCells groupHeaderOps) := congrArg BitVec.toNat (keep j h)
  have ready : ScannedHashArgs e σ m i c base start (levelBits σ m i) :=
    ⟨(keep 1 (by decide)).trans ptr,(val 2 (by decide)).trans word,(val 3 (by decide)).trans area,
     (keep 10 (by decide)).trans depth,(keep 12 (by decide)).trans counter,(keep 34 (by decide)).trans scale,
     (keep 35 (by decide)).trans root,(val 36 (by decide)).trans level,hash,(val 32 (by decide)).trans prime⟩
  have inner : ∀ j < 19,P[e.pc+j]?=scanSeedArgs[j]?.map Assignment.instr := by
    intro j hj
    rw [show e.pc=a.pc+15 from pc,Nat.add_assoc,site (15+j) (by omega),scannedGroupCode,
      List.getElem?_append_right (by change 15 ≤ 15+j;omega)]
    simp only [List.length_map,show groupHeaderOps.length=15 from rfl,Nat.add_sub_cancel_left,List.getElem?_map]
  obtain ⟨atZ,len,primeSize,image,inZ,outZ,coinZ,remain,foot⟩:=prepare_scanned_hash ω e inner ready hw room lenFit
  have eqn : z=run P ω e 19 := run_add P ω a 15 19
  have full : z.written⊆a.written∪Finset.range 59 := by
    rw [eqn]
    have small : e.written⊆a.written∪Finset.range 59 :=
      (used 15 le_rfl).trans (Finset.union_subset_union_right (by decide : regCells groupHeaderOps⊆Finset.range 59))
    exact foot.trans (Finset.union_subset small ((Finset.range_mono (by decide : 58 ≤ 59)).trans Finset.subset_union_right))
  rw [eqn]
  refine ⟨atZ.trans (congrArg (·+19) pc),len,primeSize,?_,(congrArg BitVec.toNat (remain 58 le_rfl)).trans num,
    inZ.trans ins,outZ.trans outs,coinZ.trans coins,?_,fun h hh=>(run_written_mono P ω a hh).trans full⟩
  · rw [←keep 37 (by decide)]
    exact image
  · intro j hi
    exact (remain j (by omega)).trans (keep j (fun h=> Nat.not_lt_of_ge hi
      (Finset.mem_range.mp ((by decide : regCells groupHeaderOps⊆Finset.range 59) h))))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionScannedBanks -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem install_scanned_banks {P : Program} {w b d base seeds cap bits : ℕ}
    (ω : ℕ→BitVec w) (a : Config w) (label : BitVec w)
    (site : ∀ j < 10,P[a.pc+j]?=scannedBankOps[j]?.map Assignment.instr)
    (ready : PreparedHashArgs a b base seeds cap bits label) (rounds : (a.mem 6).toNat=d)
    (wide : 4*hashQ b+2 ≤ w) (room : seeds+cap+cap < 2^w)
    (work : d*(4*hashQ b+2)+4*hashQ b ≤ cap) :
    let q:=hashQ b
    let frames:=seeds+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    let z:=run P ω a 10
    z.pc=a.pc+10 ∧ JobLoopRegs z d q base jobs frames (hashPrime b) ∧
      PreparedHashArgs z b base seeds cap bits label ∧ z.mem 58=a.mem 58 ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j∉regCells scannedBankOps,z.mem j=a.mem j) ∧ ∀ h ≤ 10,(run P ω a h).written⊆a.written∪Finset.range 31 := by
  intro q frames jobs z
  obtain ⟨pc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω scannedBankOps a site
  change z.mem=regEval scannedBankOps a.mem at mem
  have stay (j : ℕ) (h : j∉regCells scannedBankOps) : z.mem j=a.mem j := by
    rw [mem]; exact regEval_preserves _ _ _ h
  have val (j : ℕ) (h : j∉regCells scannedBankOps) := congrArg BitVec.toNat (stay j h)
  have hw : 2 ≤ w := by change 4*q+2 ≤ w at wide;omega
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have u2 : ((1:BitVec w)+1).toNat=2 := by
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by have:=Nat.lt_two_pow_self (n:=w);omega)]
  let qv:=a.mem 45/((1:BitVec w)+1)
  let four:=(qv+qv)+(qv+qv)
  let stride:=four+((1:BitVec w)+1)
  have qNat : qv.toNat=q := by rw [show qv=a.mem 45/((1:BitVec w)+1) from rfl,BitVec.toNat_udiv,u2,ready.hashSize]; rfl
  have limit : 4*q+2 < 2^w := wide.trans_lt Nat.lt_two_pow_self
  have twice : (qv+qv).toNat=q+q := by rw [BitVec.toNat_add,qNat,Nat.mod_eq_of_lt (by omega)]
  have fourNat : four.toNat=4*q := by dsimp only [four];rw [BitVec.toNat_add,twice,Nat.mod_eq_of_lt (by omega)];omega
  have strideNat : stride.toNat=4*q+2 := by dsimp only [stride];rw [BitVec.toNat_add,fourNat,u2,Nat.mod_eq_of_lt limit]
  have mulNat : (a.mem 6*stride).toNat=d*(4*q+2) := by
    rw [BitVec.toNat_mul,rounds,strideNat,Nat.mod_eq_of_lt (by change d*(4*q+2)+4*q ≤ cap at work; omega)]
  have subtotal : (a.mem 31+a.mem 6*stride).toNat=frames+d*(4*q+2) := by
    rw [BitVec.toNat_add,ready.frames,mulNat,Nat.mod_eq_of_lt (by change d*(4*q+2)+4*q ≤ cap at work;omega)]
  have total : (a.mem 31+a.mem 6*stride+four).toNat=jobs := by
    rw [BitVec.toNat_add,subtotal,fourNat,Nat.mod_eq_of_lt (by dsimp only [frames];change d*(4*q+2)+4*q ≤ cap at work;omega)]
    dsimp only [jobs];omega
  have registers : z.mem 12=qv ∧ z.mem 23=stride ∧ z.mem 17=a.mem 6 ∧ z.mem 30=a.mem 31+a.mem 6*stride+four := by
    rw [mem]
    simp [scannedBankOps,regEval,RegOp.eval,Assignment.apply,qv,stride,four]
  have next : JobLoopRegs z d q base jobs frames (hashPrime b) :=
    ⟨(congrArg BitVec.toNat registers.1).trans qNat,(congrArg BitVec.toNat registers.2.2.1).trans rounds,
     (val 21 (by decide)).trans ready.word,(val 22 (by decide)).trans ready.heap,
     (congrArg BitVec.toNat registers.2.1).trans strideNat,(congrArg BitVec.toNat registers.2.2.2).trans total,
     (val 31 (by decide)).trans ready.frames,(val 32 (by decide)).trans ready.modulus⟩
  have saved : PreparedHashArgs z b base seeds cap bits label :=
    ⟨(val 21 (by decide)).trans ready.word,(val 22 (by decide)).trans ready.heap,(val 24 (by decide)).trans ready.seed,
     (val 31 (by decide)).trans ready.frames,(val 32 (by decide)).trans ready.modulus,(val 45 (by decide)).trans ready.hashSize,
     (val 46 (by decide)).trans ready.labelSize,(val 50 (by decide)).trans ready.countZero,(val 51 (by decide)).trans ready.valueZero,
     (stay 56 (by decide)).trans ready.labelAt,(val 57 (by decide)).trans ready.left⟩
  refine ⟨pc,next,saved,stay 58 (by decide),ins,outs,coins,stay,?_⟩
  intro h hh
  apply (run_written_mono P ω a hh).trans
  rw [show z.written=a.written∪regCells scannedBankOps from writes]
  exact Finset.union_subset_union_right (by decide)

end ExactPatternStream.HashProof
end

/- Stage.HashRoundCount -/
section
namespace ExactPatternStream.HashProof

theorem roundsD_two : roundsD 2 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le (s := {r | dNext^[r] 2 = 2})
  rfl

theorem roundsD_succ_step {d : ℕ} (h : 2 < d) :
    roundsD d = roundsD (dNext d) + 1 := by
  have hn : 2 ≤ dNext d := by unfold dNext; omega
  have witness : dNext^[roundsD (dNext d) + 1] d = 2 := by
    rw [Function.iterate_succ_apply, rounds_reach _ hn]
  have upper : roundsD d ≤ roundsD (dNext d) + 1 :=
    Nat.sInf_le (s := {r | dNext^[r] d = 2}) witness
  have atD := rounds_reach d (by omega)
  cases k : roundsD d with
  | zero => rw [k] at atD; change d = 2 at atD; omega
  | succ j =>
    rw [k, Function.iterate_succ_apply] at atD
    have lower : roundsD (dNext d) ≤ j :=
      Nat.sInf_le (s := {r | dNext^[r] (dNext d) = 2}) atD
    omega

end ExactPatternStream.HashProof
end

/- Stage.HashRoundCountRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks HashProof

private theorem lemma92HashRoundCountRAM_round_loop {w : ℕ} (ω : ℕ → BitVec w) (d : ℕ) (hd : 2 ≤ d)
    (cap : 2*d < 2^w) (three : 6 < 2^w) (j : ℕ) (c : Config w) (pc : c.pc=15)
    (dim : (c.mem 0).toNat=d) (unit : c.mem 1=1) (divisor : (c.mem 5).toNat=3)
    (cnt : c.mem 6=BitVec.ofNat w j) :
    let y := run hashRoundCountCode ω c (6*roundsD d+2)
    y.pc=21 ∧ y.mem 6=BitVec.ofNat w (j+roundsD d) := by
  induction d using Nat.strong_induction_on generalizing j c with
  | h d ih =>
    by_cases base : d=2
    · have sign : (c.mem 0-c.mem 5).msb=true := by
        rw [signed_compare _ _ (by omega) (by omega),dim,divisor,base]; decide
      simp [base,roundsD_two,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,sign,cnt]
    · have shrink : dNext d < d := by unfold dNext; omega
      have nextlo : 2 ≤ dNext d := by unfold dNext; omega
      have eqRound := roundsD_succ_step (show 2 < d by omega)
      have sign : (c.mem 0-c.mem 5).msb=false := by
        rw [signed_compare _ _ (by omega) (by omega),dim,divisor,decide_eq_false (by omega)]
      have quo : (c.mem 0/c.mem 5).toNat=d/3 := by rw [BitVec.toNat_udiv,dim,divisor]
      have red : (c.mem 0-(c.mem 0/c.mem 5)).toNat=dNext d := by
        rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,dim,quo]; omega),dim,quo]
        unfold dNext; omega
      let y := run hashRoundCountCode ω c 6
      have hstep : y.pc=15 ∧ (y.mem 0).toNat=dNext d ∧ y.mem 1=1 ∧
          (y.mem 5).toNat=3 ∧ y.mem 6=BitVec.ofNat w (j+1) := by
        simp [y,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,sign,red,unit,divisor,cnt,BitVec.ofNat_add]
      obtain ⟨pc',n',u',f',j'⟩ := hstep
      have finish := ih (dNext d) shrink nextlo (by omega) (j+1) y pc' n' u' f' j'
      dsimp only
      rw [show 6*roundsD d+2=6+(6*roundsD (dNext d)+2) by omega,run_add]
      exact ⟨finish.1,finish.2.trans (congrArg (BitVec.ofNat w) (by omega))⟩

theorem hash_round_count_machine {w L b : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=0) (len : (c.mem 0).toNat=L) (width : (c.mem 2).toNat=b)
    (room : 2*(L+b+4) < 2^w) :
    ∃ t, (run hashRoundCountCode ω c t).pc=21 ∧
      (run hashRoundCountCode ω c t).mem 6=BitVec.ofNat w (hashRounds L b) := by
  let a := run hashRoundCountCode ω c 4
  have setup : a.pc=4 ∧ (a.mem 0).toNat=L ∧ (a.mem 2).toNat=b ∧ a.mem 1=1 ∧
      a.mem 3=BitVec.ofNat w 2 ∧ a.mem 5=BitVec.ofNat w 3 ∧ a.mem 6=0 := by
    simp [a,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,len,width]
    exact ⟨(BitVec.ofNat_add 1 1).symm,by rw [← BitVec.ofNat_add 1 1]; exact (BitVec.ofNat_add 2 1).symm⟩
  obtain ⟨ap,alen,awid,au,atwo,athree,az⟩ := setup
  have two : (a.mem 3).toNat=2 := by rw [atwo,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have three : (a.mem 5).toNat=3 := by rw [athree,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  by_cases hl : L ≤ b
  · have sign : (a.mem 2-a.mem 0).msb=false := by
      rw [signed_compare _ _ (by omega) (by omega),awid,alen,decide_eq_false (by omega)]
    refine ⟨4+3,?_⟩
    rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
    simp [run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,ap,sign,az,hashRounds,hl]
  have sign : (a.mem 2-a.mem 0).msb=true := by
    rw [signed_compare _ _ (by omega) (by omega),awid,alen,decide_eq_true (by omega)]
  let y := run hashRoundCountCode ω a 2
  have prefixState : y.pc=7 ∧ (y.mem 0).toNat=L ∧ (y.mem 2).toNat=b ∧ y.mem 1=1 ∧
      (y.mem 3).toNat=2 ∧ (y.mem 5).toNat=3 ∧ y.mem 6=0 := by
    simp [y,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,ap,sign,alen,awid,au,two,three,az]
  obtain ⟨yp,ylen,ywid,yu,ytwo,ythree,yz⟩ := prefixState
  by_cases hb : b ≤ 3
  · have small : (y.mem 5-y.mem 2).msb=false := by
      rw [signed_compare _ _ (by omega) (by omega),ythree,ywid,decide_eq_false (by omega)]
    refine ⟨4+(2+3),?_⟩
    rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
    rw [run_add, ←show y=run hashRoundCountCode ω a 2 from rfl]
    simp [run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,yp,small,yz,hashRounds,hb]
  have large : (y.mem 5-y.mem 2).msb=true := by
    rw [signed_compare _ _ (by omega) (by omega),ythree,ywid,decide_eq_true (by omega)]
  let z := run hashRoundCountCode ω y 2
  have dispatch : z.pc=10 ∧ (z.mem 0).toNat=L ∧ (z.mem 2).toNat=b ∧ z.mem 1=1 ∧
      (z.mem 3).toNat=2 ∧ (z.mem 5).toNat=3 ∧ z.mem 6=0 := by
    simp [z,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,yp,large,ylen,ywid,yu,ytwo,ythree,yz]
  obtain ⟨zp,zlen,zwid,zu,ztwo,zthree,zz⟩ := dispatch
  let q := z.mem 2/z.mem 3
  let k := q-z.mem 1
  let u := z.mem 0+k
  have one : (z.mem 1).toNat=1 := by
    rw [zu]; change 1 % 2^w=1; apply Nat.mod_eq_of_lt; omega
  have hq : q.toNat=b/2 := by dsimp only [q]; rw [BitVec.toNat_udiv,zwid,ztwo]
  have hk : k.toNat=b/2-1 := by
    dsimp only [k]
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,hq,one]; omega),hq,one]
  have hu : u.toNat=L+(b/2-1) := by
    dsimp only [u]
    rw [BitVec.toNat_add,zlen,hk,Nat.mod_eq_of_lt (by omega)]
  have num : (u-z.mem 1).toNat=L+(b/2-1)-1 := by
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,hu,one]; omega),hu,one]
  have blocks : ((u-z.mem 1)/k).toNat=hashBlocks L b := by
    rw [BitVec.toNat_udiv,num,hk]; rfl
  let v := run hashRoundCountCode ω z 5
  have vStart : v.pc=15 ∧ (v.mem 0).toNat=hashBlocks L b ∧ v.mem 1=1 ∧
      (v.mem 5).toNat=3 ∧ v.mem 6=0 := by
    dsimp [u,k,q] at blocks
    rw [zu] at blocks
    simp [v,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,zp,zu,zthree,zz]
    simpa using blocks
  obtain ⟨vp,vD,vu,vthree,vz⟩ := vStart
  have blo := at_least_three_blocks (L:=L) (b:=b) (by omega) (by omega)
  have bound : hashBlocks L b ≤ L+(b/2-1)-1 := Nat.div_le_self _ _
  have finish := lemma92HashRoundCountRAM_round_loop ω (hashBlocks L b) (by omega) (by omega) (by omega) 0 v vp vD vu vthree vz
  refine ⟨4+(2+(2+(5+(6*roundsD (hashBlocks L b)+2)))),?_⟩
  rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
  rw [run_add, ←show y=run hashRoundCountCode ω a 2 from rfl]
  rw [run_add, ←show z=run hashRoundCountCode ω y 2 from rfl]
  rw [run_add]
  exact ⟨finish.1,by simpa [hashRounds,hl,hb] using finish.2⟩

end ExactPatternStream.MachineProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem rounds_le_blocks {d : ℕ} (hd : 2≤ d) : roundsD d≤ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d=2
    · subst d
      exact (Nat.sInf_le (show (0:ℕ)∈{t | dNext^[t] 2=2} from rfl)).trans (by decide)
    have small : dNext d< d := by unfold dNext; omega
    have two : 2≤ dNext d := by unfold dNext; omega
    have hit:=HashProof.rounds_reach _ two
    have mem : roundsD (dNext d)+1∈{t | dNext^[t] d=2} := by
      change dNext^[roundsD (dNext d)+1] d=2; rwa [Function.iterate_succ_apply]
    exact (Nat.sInf_le mem).trans (by have:=ih _ small two; omega)

theorem hashRounds_le_length (L b : ℕ) : hashRounds L b≤ L := by
  unfold hashRounds
  split_ifs with h
  · omega
  · have hL : b< L := by omega
    have hb : 4≤ b := by omega
    have hr:=rounds_le_blocks (d:=hashBlocks L b) (by have:=HashProof.at_least_three_blocks hL hb; omega)
    apply hr.trans
    let w:=hashQ b-1
    have hw : 1≤ w := by dsimp [w,hashQ]; omega
    change (L+w-1)/w≤ L
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    have hh:=Nat.le_mul_of_pos_right L hw
    rw [Nat.succ_mul]; omega

end ExactPatternStream.SoundProof
end

/- Stage.HashRoundCountPlaced -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92HashRoundCountPlaced_hash_count_frame {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    let d := run hashRoundCountCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 7 ≤ i → d.mem i=c.mem i) := by
  have one (z : Config w) : let a := step hashRoundCountCode ω z
      a.input=z.input ∧ a.output=z.output ∧ a.coinPos=z.coinPos ∧
      ∀ i, 7 ≤ i → a.mem i=z.mem i := by
    cases h : hashRoundCountCode[z.pc]? with
    | none => simp [step,h]
    | some ins =>
      have hx := List.mem_of_getElem? h
      simp only [hashRoundCountCode,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,h,Config.assign] <;> first
        | split <;> simp
        | intro i hi; apply Function.update_of_ne; omega
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨a,b,e,f⟩ := one (run hashRoundCountCode ω c t)
    rw [run_succ]
    exact ⟨a.trans ih.1,b.trans ih.2.1,e.trans ih.2.2.1,fun i h => (f i h).trans (ih.2.2.2 i h)⟩

private theorem lemma92HashRoundCountPlaced_hash_count_writes {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run hashRoundCountCode ω c t).written ⊆ c.written∪Finset.range 7 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I hi
  simp only [hashRoundCountCode,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [WritesWithin,Finset.mem_union]

theorem inline_hash_round_count {Q : Program} {entry w L b : ℕ}
    (code : AtBoundary Q hashRoundCountCode entry 21) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=entry) (len : (c.mem 0).toNat=L) (width : (c.mem 2).toNat=b)
    (room : 2*(L+b+4) < 2^w) :
    ∃ t, let z := run Q ω c t
      z.pc=entry+21 ∧ (z.mem 6).toNat=hashRounds L b ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ i, 7 ≤ i → z.mem i=c.mem i) ∧
      ∀ j ≤ t,(run Q ω c j).written ⊆ c.written∪Finset.range 7 := by
  let a := {c with pc:=0}
  have start : atBase entry a=c := by cases c; simp_all [a,atBase]
  obtain ⟨t,loc,count⟩ := hash_round_count_machine ω a rfl len width room
  let y := run hashRoundCountCode ω a t
  obtain ⟨s,finish,trace⟩ := inline_to_halt code (by decide) (by decide) ω a y ⟨t,rfl⟩ loc
  rw [start] at finish trace
  obtain ⟨input,output,cursor,frame⟩ := lemma92HashRoundCountPlaced_hash_count_frame ω a t
  have bound := SoundProof.hashRounds_le_length L b
  have small : (y.mem 6).toNat=hashRounds L b := by
    change ((run hashRoundCountCode ω a t).mem 6).toNat=_
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨s,?_⟩
  dsimp only
  rw [finish]
  refine ⟨congrArg (entry+·) loc,small,input,output,cursor,frame,?_⟩
  intro j hj
  rw [trace j hj]
  exact lemma92HashRoundCountPlaced_hash_count_writes ω a j

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionGroupIsolation -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof CounterProof

theorem callback_continue_preserves_bits {P : Program} {w b base jobs frames entry σ m i : Nat}
    (site : ProjectionCallbackContinueAt P entry) (seeds : List (Nat×Nat)) (previous : List Label) (x : Label)
    (legal : Coded σ m i x) (labelFit : levelBits σ m i ≤ w) (safe : 58 ≤ base)
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (label : c.mem 37=packedLabelWord w σ m i x) (bits : (c.mem 46).toNat=levelBits σ m i) :
    let d:=seeds.length
    let q:=hashQ b
    ProjectionLimits w d b base jobs frames → frames+d*(4*q+2)+4*q ≤ jobs →
    SavedProjectionAt c d b base jobs frames ((keyOf σ m i previous).foldl (projectionParserStep b d) ((0,0),initWords seeds)) →
    ∃ t,let z:=run P ω c t
      z.pc=entry+414 ∧ SavedProjectionAt z d b base jobs frames
        ((keyOf σ m i (previous++[x])).foldl (projectionParserStep b d) ((0,0),initWords seeds)) ∧
      (∀ j,j < frames ∨ jobs+(d+1)*(4*q+2) ≤ j → readBit z.mem base j=readBit c.mem base j) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ∀ u ≤ t,(run P ω c u).written⊆c.written∪projectionContinueCells w b base jobs frames d := by
  intro d q limits gap stored
  let initial:ProjectionParserWords:=((0,0),initWords seeds)
  let s:=(keyOf σ m i previous).foldl (projectionParserStep b d) initial
  let next:=(keyOf σ m i (previous++[x])).foldl (projectionParserStep b d) initial
  let a:=run P ω c 34
  obtain ⟨aPC,state,incoming,width,inA,outA,coinA,keepA,usedA⟩:=resume_projection_label site.resume ω c pc s stored limits safe
  obtain ⟨n,loc,live,_,_,inE,outE,coinE,mask,_,usedE⟩:=run_projection_label_masked site.word ω limits safe
    previous x legal labelFit a aPC initial state (incoming.trans label) ((congrArg BitVec.toNat width).trans bits)
  let e:=run P ω a n
  obtain ⟨one,two⟩:=key_terminal_fits (d:=d) limits.ordinary (keyOf σ m i (previous++[x])) seeds
  obtain ⟨stop,persist,inz,outz,coinz,outside,_,usedZ⟩:=pause_projection_label site.pause ω e loc next live limits safe gap one two
  have beforeRead (j : Nat) : readBit a.mem base j=readBit c.mem base j := by
    have cells:resumeLabelCells⊆Finset.range 58 := by decide
    have le:=Nat.le_add_right base (j/w)
    unfold readBit
    rw [keepA _ (fun h=> Nat.not_lt_of_ge (safe.trans le) (Finset.mem_range.mp (cells h)))]
  have frameEnd : frames+d*(4*q+2) ≤ jobs := by omega
  refine ⟨34+(n+41),?_⟩
  dsimp only
  rw [run_add P ω c,run_add P ω a]
  refine ⟨stop,persist,?_,inz.trans (inE.trans inA),outz.trans (outE.trans outA),coinz.trans (coinE.trans coinA),?_⟩
  · intro j away
    change ∀ y, y < frames+d*(4*q+2) ∨ frames+d*(4*q+2)+4*q ≤ y → _ at outside
    change ProjectionBankFrame d q base jobs frames a e at mask
    exact (outside j (by omega)).trans ((mask j (by omega) (by omega)).trans (beforeRead j))
  · let region:=projectionContinueCells w b base jobs frames d
    have incA : resumeLabelCells⊆region := Finset.subset_union_left.trans Finset.subset_union_left
    have incE : projectionWordCells∪projectionParserCells w base jobs frames d q⊆region := Finset.subset_union_right.trans Finset.subset_union_left
    have incZ : pauseLabelCells base (frames+d*(4*q+2)) w⊆region := Finset.subset_union_right
    have atA:=usedA.trans (Finset.union_subset_union_right incA)
    have atE:=(usedE n le_rfl).trans (Finset.union_subset atA (incE.trans Finset.subset_union_right))
    have atZ:=(usedZ 41 le_rfl).trans (Finset.union_subset atE (incZ.trans Finset.subset_union_right))
    intro u hu
    exact (run_written_mono P ω c hu).trans (by rw [run_add P ω c,run_add P ω a];exact atZ)

end ExactPatternStream.HashProof
end

/- Stage.PhysicalSweepScan -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_callback_layout {P : Program} {w σ m i c base start entry : ℕ}
    (site : ScannedCallbackAt P entry) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (x : Label) (label : a.mem 37=packedLabelWord w σ m i x) (R : Finset ℕ)
    (ptr : a.mem 1=BitVec.ofNat w start) (word : (a.mem 2).toNat=w) (heap : (a.mem 3).toNat=base)
    (depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2))) (counter : a.mem 12=BitVec.ofNat w c)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)) (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (labelSize : (a.mem 36).toNat=levelBits σ m i) (prime : (a.mem 32).toNat=hashPrime (hashB σ m))
    (alphabet : 1 ≤ σ) (positive : 0 < hashB σ m) (safe : 59 ≤ base)
    (old : a.written⊆R) (low : Finset.range 59⊆R) :
    let b:=hashB σ m
    let L:=(c+2)*levelBits σ m i
    let cap:=countHashBits σ m i c
    let d:=hashRounds L b
    let q:=hashQ b
    let frames:=start+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    4*q+2 ≤ w → d*(4*q+2)+4*q ≤ cap → 2*(L+b+4)<2^w → start+cap+cap<2^w →
    ∃ t,InternalLabelDelivery P ω a t (entry+66) σ m i d b base jobs frames x R ∧
      let z:=run P ω a t
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,readBit z.mem base j=readBit a.mem base j) ∧
      (z.mem 24).toNat=start ∧ (∀ j∈({10,38,39,42,43,44}:Finset Nat),z.mem j=a.mem j) ∧ ∀ h ≤ t,(run P ω a h).written⊆R := by
  intro b L cap d q frames jobs wide workFits room endFits
  let f:=run P ω a 34
  have atScan : ∀ j < 34,P[a.pc+j]?=scannedGroupCode[j]? := by simpa only [pc] using site.prep
  obtain ⟨pcF,lenF,widthF,ready,_,inF,outF,coinF,frameF,writesF⟩:=
    prepare_group_from_scanner ω a atScan ptr word heap depth counter scale root labelSize prime alphabet positive
      (by change start+2*cap < 2^w;omega) (show L < 2^w by omega)
  have fLoc : f.pc=entry+34 := pcF.trans (congrArg (·+34) pc)
  obtain ⟨n,pcG,rounds,inG,outG,coinG,frameG,writesG⟩:=inline_hash_round_count site.rounds ω f fLoc lenF widthF room
  let g:=run P ω f n
  let h:=run P ω g 10
  have gLoc : g.pc=entry+55 := pcG
  have atBanks : ∀ j < 10,P[g.pc+j]?=scannedBankOps[j]?.map Assignment.instr := by simpa only [gLoc] using site.banks
  obtain ⟨loc,regs,installed,_,inH,outH,coinH,frameH,writesH⟩:=install_scanned_banks ω g (a.mem 37)
    atBanks (ready.saved frameG) rounds wide endFits workFits
  have hLoc : h.pc=entry+65 := loc.trans (congrArg (·+10) gLoc)
  let z:=h.assign 37 (h.mem 56)
  have zRun : run P ω h 1=z := by change step P ω h=_;simp [step,hLoc,site.restore,z]
  have total : run P ω a (34+(n+(10+1)))=z := by rw [run_add,run_add,run_add]; exact zRun
  have unaltered (j : ℕ) (away : j ≠ 37) : z.mem j=h.mem j := Function.update_of_ne away ..
  have val (j : ℕ) (away : j ≠ 37) := congrArg BitVec.toNat (unaltered j away)
  have kept : JobLoopRegs z d q base jobs frames (hashPrime b) :=
    ⟨(val 12 (by decide)).trans regs.shift,(val 17 (by decide)).trans regs.depth,(val 21 (by decide)).trans regs.word,
     (val 22 (by decide)).trans regs.area,(val 23 (by decide)).trans regs.stride,(val 30 (by decide)).trans regs.originAt,
     (val 31 (by decide)).trans regs.framesAt,(val 32 (by decide)).trans regs.modulus⟩
  have mem (j : ℕ) (high : 59 ≤ j) : z.mem j=a.mem j := by
    have away : j∉regCells scannedBankOps := fun h=> Nat.not_lt_of_ge (show 31≤ j by omega)
      (Finset.mem_range.mp ((by decide : regCells scannedBankOps⊆Finset.range 31) h))
    rw [unaltered j (by omega),frameH j away,frameG j (by omega),frameF j high]
  have bits (j : ℕ) : readBit z.mem base j=readBit a.mem base j := by
    unfold readBit;rw [mem _ (safe.trans (Nat.le_add_right ..))]
  have fBound : f.written⊆R := (writesF 34 le_rfl).trans (Finset.union_subset old low)
  have gBound : g.written⊆R := (writesG n le_rfl).trans
    (Finset.union_subset fBound ((Finset.range_mono (by decide : 7 ≤ 59)).trans low))
  have hBound : h.written⊆R := (writesH 10 le_rfl).trans
    (Finset.union_subset gBound ((Finset.range_mono (by decide : 31 ≤ 59)).trans low))
  have full : z.written⊆R := Finset.insert_subset (low (by decide)) hBound
  let prep:=groupHeaderOps++scanSeedArgs
  have code : ∀ j< prep.length,P[a.pc+j]?=prep[j]?.map Assignment.instr := by
    intro j hj
    simpa only [prep,scannedGroupCode,←List.map_append,List.getElem?_map] using atScan j hj
  have fMem:f.mem=regEval prep a.mem := (reg_circuit P ω prep a code).2.1
  let held:Finset Nat:={10,38,39,42,43,44}
  have fKeep (j : Nat) (hj:j∈held):f.mem j=a.mem j := by
    rw [fMem];apply regEval_preserves
    exact Finset.disjoint_left.mp (by decide : Disjoint held (regCells prep)) hj
  have zKeep (j : Nat) (hj:j∈held):z.mem j=a.mem j := by
    have n37:j≠37 := by rintro rfl;exact (by decide : 37∉held) hj
    have ge:7≤ j := by
      have lt : j∉Finset.range 7 := Finset.disjoint_left.mp (by decide : Disjoint held (Finset.range 7)) hj
      simpa using lt
    rw [unaltered j n37,frameH j (Finset.disjoint_left.mp (by decide : Disjoint held (regCells scannedBankOps)) hj),frameG j ge,fKeep j hj]
  refine ⟨34+(n+(10+1)),?_,?_⟩
  · constructor <;> rw [total]
    · exact congrArg (·+1) hLoc
    · change Function.update h.mem 37 (h.mem 56) 37=_
      rw [Function.update_self,installed.labelAt,label]
    · exact (val 46 (by decide)).trans installed.labelSize
    · exact (val 45 (by decide)).trans installed.hashSize
    · exact kept
    · exact fun j _ _=> bits j
    · exact full
  · dsimp only;rw [total]
    exact ⟨inH.trans (inG.trans inF),outH.trans (outG.trans outF),coinH.trans (coinG.trans coinF),
      bits,(val 24 (by decide)).trans installed.seed,zKeep,fun _ hh=>(run_written_mono P ω a hh).trans (total ▸ full)⟩

end ExactPatternStream.HashProof
end

/- Stage.PhysicalSweepFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

theorem run_callback_hash_to_parent_masked {P : Program} {w L b base jobs frames entry σ m i : Nat}
    (site : ProjectionCallbackEndAt P entry) (seed : HSeed L b) (previous : List Label) (x : Label)
    (legal : Coded σ m i x) (labelFit : levelBits σ m i ≤ w)
    (length : (keyOf σ m i (previous++[x])).length=L) (long : b < L) (fit : b ≤ w) (safe : 58 ≤ base)
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry) (width : (c.mem 45).toNat=b)
    (label : c.mem 37=packedLabelWord w σ m i x) (bits : (c.mem 46).toNat=levelBits σ m i) :
    let seeds:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
    let d:=seeds.length
    let region:=resumeLabelCells∪insert 41 (insert 56 (projectionWordCells∪projectionParserCells w base jobs frames d (hashQ b)))
    ProjectionLimits w d b base jobs frames →
    SavedProjectionAt c d b base jobs frames ((keyOf σ m i previous).foldl (projectionParserStep b d) ((0,0),initWords seeds)) →
    ∃ t,let z:=run P ω c t
      z.pc=entry+1080 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed (keyOf σ m i (previous++[x])))).toNat ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ ProjectionBankFrame d (hashQ b) base jobs frames c z ∧ (∀ j∉region,z.mem j=c.mem j) ∧
      ∀ u ≤ t,(run P ω c u).written⊆c.written∪region := by
  intro seeds d region limits stored
  let s:=(keyOf σ m i previous).foldl (projectionParserStep b d) ((0,0),initWords seeds)
  let a:=run P ω c 34
  obtain ⟨aPC,state,incoming,size,inA,outA,coinA,keepA,usedA⟩:=resume_projection_label site.resume ω c pc s stored limits safe
  obtain ⟨n,landed,digest,inB,outB,coinB,maskB,keepB,usedB⟩:=run_last_projection_label_to_parent_masked site.last seed previous x
    legal labelFit length long fit safe ω a aPC ((congrArg BitVec.toNat (keepA 45 (by decide))).trans width)
    (incoming.trans label) ((congrArg BitVec.toNat size).trans bits) limits state
  refine ⟨34+n,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨landed,digest,inB.trans inA,outB.trans outA,coinB.trans coinA,?_,?_,?_⟩
  · intro j outsideJobs outsideFrames
    apply (maskB j outsideJobs outsideFrames).trans
    unfold readBit
    have small:resumeLabelCells⊆Finset.range 58 := by decide
    have ge:58≤ base+j/w := safe.trans (Nat.le_add_right ..)
    rw [keepA _ (fun h=> Nat.not_lt_of_ge ge (Finset.mem_range.mp (small h)))]
  · intro j hj
    exact (keepB j (fun h=> hj (Finset.mem_union_right _ h))).trans (keepA j (fun h=> hj (Finset.mem_union_left _ h)))
  · intro u hu
    have first:=usedA.trans (Finset.union_subset_union_right (show resumeLabelCells⊆region from Finset.subset_union_left))
    have last:=(usedB n le_rfl).trans (Finset.union_subset first (Finset.subset_union_right.trans Finset.subset_union_right))
    exact (run_written_mono P ω c hu).trans (by rw [run_add]; exact last)

end ExactPatternStream.HashProof
end

/- Stage.PhysicalSweepMarkerFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

theorem sweep_continue_masked {P : Program} {w b base jobs frames entry σ m i : Nat}
    (site : ProjectionCallbackContinueAt P entry) (seeds : List (Nat×Nat)) (previous : List Label) (x : Label)
    (legal : Coded σ m i x) (labelFit : levelBits σ m i ≤ w) (safe : 60 ≤ base)
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (label : c.mem 37=packedLabelWord w σ m i x) (bits : (c.mem 46).toNat=levelBits σ m i) :
    let d:=seeds.length
    let q:=hashQ b
    ProjectionLimits w d b base jobs frames → frames+d*(4*q+2)+4*q ≤ jobs →
    SavedProjectionAt c d b base jobs frames ((keyOf σ m i previous).foldl (projectionParserStep b d) ((0,0),initWords seeds)) →
    ∃ t,let z:=run P ω c t
      z.pc=entry+414 ∧ SavedProjectionAt z d b base jobs frames
        ((keyOf σ m i (previous++[x])).foldl (projectionParserStep b d) ((0,0),initWords seeds)) ∧
      (∀ j,j < frames ∨ jobs+(d+1)*(4*q+2) ≤ j → readBit z.mem base j=readBit c.mem base j) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ j∉projectionContinueCells w b base jobs frames d,z.mem j=c.mem j) ∧
      ∀ u ≤ t,(run P ω c u).written⊆c.written∪projectionContinueCells w b base jobs frames d := by
  intro d q limits gap stored
  let clean:Config w:={c with written:=∅}
  have zero:withPriorWrites c.written clean=c := by simp [clean,withPriorWrites]
  have replay (t : Nat) : run P ω c t=withPriorWrites c.written (run P ω clean t) := by
    conv_lhs => rw [←zero]
    exact run_prior P ω _ _ _
  have fresh : SavedProjectionAt clean d b base jobs frames
      ((keyOf σ m i previous).foldl (projectionParserStep b d) ((0,0),initWords seeds)) :=
    stored.groupFrame (by omega) (by intros;rfl)
  obtain ⟨t,stop,image,mask,ins,out,coin,used⟩:=callback_continue_preserves_bits site seeds previous x legal labelFit (by omega)
    ω clean pc label bits limits gap fresh
  have own:(run P ω clean t).written⊆projectionContinueCells w b base jobs frames d := by
    simpa only [clean,Finset.empty_union] using used t le_rfl
  refine ⟨t,?_⟩
  dsimp only
  rw [replay t]
  refine ⟨stop,?_,mask,ins,out,coin,?_,?_⟩
  · exact image.groupFrame safe (by intros;rfl)
  · intro j away
    exact run_mem_of_unwritten P ω clean t j (fun h=> away (own h))
  · intro u hu
    rw [replay u]
    have hu' : (run P ω clean u).written⊆projectionContinueCells w b base jobs frames d :=
      (run_written_mono P ω clean hu).trans own
    exact Finset.union_subset (hu'.trans Finset.subset_union_right) Finset.subset_union_left

end ExactPatternStream.HashProof
end

/- Stage.AlternateScanFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

private theorem lemma92AlternateScanFrame_outsideReplayBanks {d q jobs frames j : Nat} (gap:frames+d*(4*q+2)+4*q≤ jobs)
    (hj:j< frames ∨ jobs+(d+1)*(4*q+2)≤ j) :
    (j< jobs ∨ jobs+(d+1)*(4*q+2)≤ j) ∧ (j< frames ∨ frames+d*(4*q+2)≤ j) := by
  have le := Nat.le_add_right jobs ((d+1)*(4*q+2))
  rcases hj with before|after
  · exact ⟨Or.inl (by omega),Or.inl before⟩
  · exact ⟨Or.inr after,Or.inr (by omega)⟩

private theorem lemma92AlternateScanFrame_replayDispatchBit {w base : Nat} {a c:Config w} (safe:60≤ base)
    (keep:∀ j,j≠37 → j≠58 → j≠59 → a.mem j=c.mem j) (j:Nat) :
    readBit a.mem base j=readBit c.mem base j := by
  unfold readBit
  have low:60≤ base+j/w := safe.trans (Nat.le_add_right ..)
  rw [keep _ (by omega) (by omega) (by omega)]

theorem run_learned_group_replay_masked {P : Program} {w L b base jobs frames entry σ m i : Nat}
    (site : ReplayGroupAt P entry) (seed : HSeed L b) (u v : Label)
    (legalU : Coded σ m i u) (legalV : Coded σ m i v)
    (labelFit : levelBits σ m i ≤ w) (long : b < L) (fit : b ≤ w) (safe : 60 ≤ base)
    (ω : Nat→BitVec w) :
    let seeds:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
    let d:=seeds.length
    let q:=hashQ b
    let region:=projectionGroupCells w b base jobs frames d
    ProjectionLimits w d b base jobs frames → frames+d*(4*q+2)+4*q ≤ jobs →
    ∀ (n : Nat) (previous : List Label) (c : Config w), c.pc=entry →
    (c.mem 39=packedLabelWord w σ m i u) → (c.mem 40=packedLabelWord w σ m i v) → (c.mem 45).toNat=b → (c.mem 46).toNat=levelBits σ m i → (c.mem 58).toNat=n+1 →
    2*(n+1) < 2^w → (keyOf σ m i (previous++(List.replicate n u++[v]))).length=L →
    SavedProjectionAt c d b base jobs frames ((keyOf σ m i previous).foldl (projectionParserStep b d) ((0,0),initWords seeds)) →
    ∃ t,let z:=run P ω c t
      z.pc=entry+1504 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed (keyOf σ m i (previous++(List.replicate n u++[v]))))).toNat ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ j,j< frames ∨ jobs+(d+1)*(4*q+2)≤ j → readBit z.mem base j=readBit c.mem base j) ∧
      ∀ u ≤ t,(run P ω c u).written⊆c.written∪region := by
  intro seeds d q region limits gap n
  have headCells : ({37,58,59} : Finset Nat)⊆region := Finset.subset_union_left.trans Finset.subset_union_left
  have contCells : projectionContinueCells w b base jobs frames d⊆region := Finset.subset_union_right.trans Finset.subset_union_left
  have endCells : projectionEndCells w b base jobs frames d⊆region := Finset.subset_union_right
  induction n with
  | zero =>
    intro previous c pc uword vword width bits count small length saved
    let a:=run P ω c 9
    obtain ⟨loc,digit,_,ins,outs,coin,keep,used⟩:=
      replay_group_dispatch site ω c pc count small
    obtain ⟨n,stop,hash,ins',outs',coin',mask,_,used'⟩:=run_callback_hash_to_parent_masked site.last seed previous v
      legalV labelFit (by simpa using length) long fit (by omega) ω a (by simpa using loc)
      ((congrArg BitVec.toNat (keep 45 (by decide) (by decide) (by decide))).trans width) (by simpa [a,vword] using digit)
      ((congrArg BitVec.toNat (keep 46 (by decide) (by decide) (by decide))).trans bits)
      limits (saved.groupFrame safe keep)
    refine ⟨9+n,?_⟩
    dsimp only
    rw [run_add]
    refine ⟨stop,by simpa using hash,ins'.trans ins,outs'.trans outs,coin'.trans coin,?_,?_⟩
    · intro j hj
      obtain ⟨jj,jf⟩:=lemma92AlternateScanFrame_outsideReplayBanks gap hj
      exact (mask j jj jf).trans (lemma92AlternateScanFrame_replayDispatchBit safe keep j)
    · intro u hu
      apply (run_written_mono P ω c hu).trans
      rw [run_add]
      exact (used' n le_rfl).trans (Finset.union_subset (used.trans (Finset.union_subset_union_right headCells)) (endCells.trans Finset.subset_union_right))
  | succ n ih =>
    intro previous c pc uword vword width bits count small length saved
    let a:=run P ω c 9
    obtain ⟨loc,digit,rem,ins,outs,coin,keep,used⟩:=
      replay_group_dispatch site ω c pc count small
    obtain ⟨k,stop,stored,maskA,ins',outs',coin',keep',used'⟩:=sweep_continue_masked site.more seeds previous u
      legalU labelFit (by omega) ω a (by simpa using loc) (by simpa only [Nat.succ_ne_zero,if_false,uword] using digit)
      ((congrArg BitVec.toNat (keep 46 (by decide) (by decide) (by decide))).trans bits)
      limits gap (saved.groupFrame safe keep)
    let e:=run P ω a k
    let f:Config w:={e with pc:=entry}
    have xpc:e.pc=entry+423 := stop
    have back:run P ω e 1=f := by
      rw [show 1=0+1 from rfl,run_succ]; change step P ω e=_
      rw [step,xpc,site.back]
    have ref (j : Nat) (hj : j=45 ∨ j=46 ∨ j=58) : f.mem j=a.mem j :=
      keep' j (continue_keeps_headers safe hj)
    have uu : f.mem 39=packedLabelWord w σ m i u :=
      (keep' 39 (replay_keeps_low safe (Or.inl rfl))).trans ((keep 39 (by decide) (by decide) (by decide)).trans uword)
    have vv : f.mem 40=packedLabelWord w σ m i v :=
      (keep' 40 (replay_keeps_low safe (Or.inr rfl))).trans ((keep 40 (by decide) (by decide) (by decide)).trans vword)
    have ww : (f.mem 45).toNat=b := by rw [ref _ (Or.inl rfl),keep _ (by decide) (by decide) (by decide),width]
    have bb : (f.mem 46).toNat=levelBits σ m i := by rw [ref _ (Or.inr (Or.inl rfl)),keep _ (by decide) (by decide) (by decide),bits]
    have cc : (f.mem 58).toNat=n+1 := by rw [ref _ (Or.inr (Or.inr rfl)),rem]
    have fst : SavedProjectionAt f d b base jobs frames
        ((keyOf σ m i (previous++[u])).foldl (projectionParserStep b d) ((0,0),initWords seeds)) :=
      stored.groupFrame safe (by intros; rfl)
    have append : (previous++[u])++(List.replicate n u++[v])=previous++(List.replicate (n+1) u++[v]) := by
      simp only [List.replicate_succ,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
    obtain ⟨t,exit,hash,endIn,endOut,endCoin,maskB,charge⟩:=ih (previous++[u]) f rfl uu vv ww bb cc
      (by omega) (append ▸ length) fst
    have link:run P ω c (9+k+1)=f := by rw [run_add P ω c (9+k) 1,run_add P ω c 9 k,back]
    have bound:f.written⊆c.written∪region :=
      (used' k le_rfl).trans (Finset.union_subset (used.trans (Finset.union_subset_union_right headCells)) (contCells.trans Finset.subset_union_right))
    refine ⟨9+k+1+t,?_⟩
    dsimp only
    rw [run_add P ω c (9+k+1) t,link]
    refine ⟨exit,hash.trans (congrArg (fun ys : List Label => (BitVec.ofBoolListBE (hashEval L b seed (keyOf σ m i ys))).toNat) append),endIn.trans (ins'.trans ins),endOut.trans (outs'.trans outs),endCoin.trans (coin'.trans coin),?_,?_⟩
    · intro j hj
      exact (maskB j hj).trans ((maskA j hj).trans (lemma92AlternateScanFrame_replayDispatchBit safe keep j))
    · intro u hu
      apply (run_written_mono P ω c hu).trans
      rw [run_add P ω c (9+k+1) t,link]
      exact (charge t le_rfl).trans (Finset.union_subset bound Finset.subset_union_right)

theorem first_learned_group_hash_masked {P : Program} {w L b base jobs frames entry σ m i n : Nat}
    (site : LearnedGroupAt P entry) (seed : HSeed L b) (h u v : Label)
    (goodH : Coded σ m i h) (goodU : Coded σ m i u) (goodV : Coded σ m i v)
    (labelFit : levelBits σ m i ≤ w) (long : b< L) (fit : b≤ w) (safe : 60≤ base)
    (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (head : c.mem 37=packedLabelWord w σ m i h) (runWord : c.mem 39=packedLabelWord w σ m i u)
    (lastWord : c.mem 40=packedLabelWord w σ m i v) (bits : (c.mem 46).toNat=levelBits σ m i)
    (hashBits : (c.mem 45).toNat=b) (count : (c.mem 58).toNat=n+1) (small : 2*(n+1)<2^w) :
    let words:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
    let d:=words.length
    let q:=hashQ b
    let region:=projectionGroupCells w b base jobs frames d
    let key:=keyOf σ m i (h::(List.replicate n u++[v]))
    key.length=L → ProjectionLimits w d b base jobs frames → frames+d*(4*q+2)+4*q≤ jobs →
    SavedProjectionAt c d b base jobs frames ((0,0),initWords words) →
    ∃ t,let z:=run P ω c t
      z.pc=entry+1918 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed key)).toNat ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ j,j< frames ∨ jobs+(d+1)*(4*q+2)≤ j → readBit z.mem base j=readBit c.mem base j) ∧
      ∀ j≤ t,(run P ω c j).written⊆c.written∪region := by
  intro words d q region key len limits gap initial
  obtain ⟨nHead,loc,stored,maskH,inH,outH,curH,keep,foot⟩:=sweep_continue_masked site.head words [] h goodH
    labelFit (by omega) ω c pc head bits limits gap initial
  let a:=run P ω c nHead
  have saved39 : a.mem 39=packedLabelWord w σ m i u := (keep 39 (replay_keeps_low safe (Or.inl rfl))).trans runWord
  have saved40 : a.mem 40=packedLabelWord w σ m i v := (keep 40 (replay_keeps_low safe (Or.inr rfl))).trans lastWord
  have keepArg (j : ℕ) (hj : j=45 ∨ j=46 ∨ j=58) : (a.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (keep j (continue_keeps_headers safe hj))
  obtain ⟨t,exit,digest,inp,out,cur,maskR,charge⟩:=run_learned_group_replay_masked site.rest seed u v goodU goodV labelFit long fit
    safe ω limits gap n [h] a loc saved39 saved40 ((keepArg 45 (by simp)).trans hashBits)
    ((keepArg 46 (by simp)).trans bits) ((keepArg 58 (by simp)).trans count) small len stored
  refine ⟨nHead+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨exit,digest,inp.trans inH,out.trans outH,cur.trans curH,fun j hj=>(maskR j hj).trans (maskH j hj),?_⟩
  intro j hj
  apply (run_written_mono P ω c hj).trans
  rw [run_add]
  apply (charge t le_rfl).trans
  apply Finset.union_subset
  · apply (foot nHead le_rfl).trans (Finset.union_subset_union_right ?_)
    exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_right

theorem first_learned_group_from_record_masked {P : Program} {w L b base seeds cap u c R tail entry σ m i n : ℕ}
    (site : LearnedRecordGroupAt P entry) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (st : CountedFieldState (HSeed L b) u c R)
    (im : HeaderImage a base seeds (countedCallbackFields (h:=cap) counterRecordSeed tail st))
    (ordinary : 4≤ b) (wide : 4*hashQ b+2≤ w) (safe : 60≤ base)
    (seedFits : hashQ b*(2*hashRounds L b)≤ cap)
    (workFits : hashRounds L b*(4*hashQ b+2)+4*hashQ b+(hashRounds L b+1)*(4*hashQ b+2)≤ cap)
    (endFits : seeds+cap+cap<2^w) (heapFits : base+(seeds+cap+cap)/w+1<2^w)
    (seedBase : (a.mem 24).toNat=seeds)
    (h r v : Label) (goodH : Coded σ m i h) (goodR : Coded σ m i r) (goodV : Coded σ m i v)
    (labelFit : levelBits σ m i≤ w) (long : b< L) (fit : b≤ w)
    (head : a.mem 37=packedLabelWord w σ m i h) (rep : a.mem 39=packedLabelWord w σ m i r)
    (lastLabel : a.mem 40=packedLabelWord w σ m i v) (bits : (a.mem 46).toNat=levelBits σ m i)
    (width : (a.mem 45).toNat=b) (count : (a.mem 58).toNat=n+1) (small : 2*(n+1)<2^w) :
    let d:=hashRounds L b
    let q:=hashQ b
    let frames:=seeds+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    let key:=keyOf σ m i (h::(List.replicate n r++[v]))
    let startup:=insert 37 (insert 56 (groupStartCells w base jobs frames d q))
    let region:=projectionGroupCells w b base jobs frames d
    key.length=L → JobLoopRegs a d q base jobs frames (hashPrime b) → ProjectionLimits w d b base jobs frames →
    ∃ t,let z:=run P ω a t
      z.pc=entry+2069 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b st.1 key)).toNat ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j< frames ∨ jobs+(d+1)*(4*q+2)≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      ∀ j≤ t,(run P ω a j).written⊆a.written∪startup∪region := by
  intro d q frames jobs key startup region len args limits
  obtain ⟨t,loc,stored,hh,ww,bb,in0,out0,coin0,mask0,keep,bound⟩:=start_on_first_callback site.openSeed ω a pc st im
    ordinary wide (by omega) seedFits workFits endFits heapFits seedBase args
  let e:=run P ω a t
  have frame (j : ℕ) (which : j=39 ∨ j=40 ∨ j=58) : e.mem j=a.mem j := by
    apply keep
    intro member
    rcases Finset.mem_insert.mp member with eq|rest
    · omega
    rcases Finset.mem_insert.mp rest with eq|rest
    · omega
    have narrow:=group_start_cells w base jobs frames d q rest
    have aj:=Nat.le_add_right base (jobs/w)
    have af:=Nat.le_add_right base (frames/w)
    simp only [SeedCells,jobKernelCells,Finset.mem_insert,Finset.mem_union,Finset.mem_range,Finset.mem_Icc] at narrow
    rcases narrow with eq|eq|(low|both)|(low|both) <;> omega
  let coords:=(List.ofFn st.1).map (fun z=>(z.1.val,z.2.val))
  have size : coords.length=d := by simp [coords,d]
  have eqGap : frames+coords.length*(4*q+2)+4*q ≤ jobs := by rw [size];dsimp only [jobs];omega
  have fitted : ProjectionLimits w coords.length b base jobs frames := size.symm ▸ limits
  obtain ⟨n',exit,value,inp,out,cur,mask1,charge⟩:=first_learned_group_hash_masked site.hash st.1 h r v goodH goodR goodV
    labelFit long fit safe ω e loc (hh.trans head) ((frame 39 (by simp)).trans rep)
    ((frame 40 (by simp)).trans lastLabel) ((congrArg BitVec.toNat bb).trans bits)
    ((congrArg BitVec.toNat ww).trans width) ((congrArg BitVec.toNat (frame 58 (by simp))).trans count)
    small len fitted eqGap (by change SavedProjectionAt e coords.length b base jobs frames ((0,0),initWords coords);rw [size];exact stored)
  refine ⟨t+n',?_⟩
  dsimp only
  rw [run_add]
  refine ⟨exit,value,inp.trans in0,out.trans out0,cur.trans coin0,fun j hj=>(mask1 j (by simpa only [←size] using hj)).trans (mask0 j hj),?_⟩
  intro j hj
  apply (run_written_mono P ω a hj).trans
  rw [run_add]
  have runFoot:=charge n' le_rfl
  change (run P ω e n').written⊆e.written∪projectionGroupCells w b base jobs frames coords.length at runFoot
  rw [size] at runFoot
  exact runFoot.trans (Finset.union_subset_union_left (bound t le_rfl))

theorem first_learned_from_scan_masked {P : Program} {w base entry σ m i c start tail R : ℕ}
    (site : ScannedLearnedAt P entry) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (h u v : Label) (goodH : Coded σ m i h) (goodU : Coded σ m i u) (goodV : Coded σ m i v)
    (ptr : a.mem 1=BitVec.ofNat w start) (word : (a.mem 2).toNat=w) (heap : (a.mem 3).toNat=base)
    (depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2))) (counter : a.mem 12=BitVec.ofNat w c)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)) (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (labelSize : (a.mem 36).toNat=levelBits σ m i) (prime : (a.mem 32).toNat=hashPrime (hashB σ m))
    (head : a.mem 37=packedLabelWord w σ m i h) (rep : a.mem 39=packedLabelWord w σ m i u)
    (lastLabel : a.mem 42=packedLabelWord w σ m i v) (count : (a.mem 43).toNat=c)
    (nonempty : 1≤ σ) (labelFit : levelBits σ m i≤ w) (safe : 60≤ base) :
    let L:=(c+2)*levelBits σ m i
    let b:=hashB σ m
    let d:=hashRounds L b
    let q:=hashQ b
    let cap:=countHashBits σ m i c
    let frames:=start+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    let group:=h::(List.replicate c u++[v])
    let region:=insert 37 (insert 56 (groupStartCells w base jobs frames d q)) ∪
      projectionGroupCells w b base jobs frames d ∪ Finset.range 60
    ∀ st : CountedFieldState (HSeed L b) (levelBits σ m i) c R,
    HeaderImage a base start (countedCallbackFields (h:=cap) counterRecordSeed tail st) →
    4≤ b → b≤ w → b< L → 4*q+2≤ w → q*(2*d)≤ cap →
    d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ cap → 2*(L+b+4)<2^w → 2*(c+1)<2^w →
    start+cap+cap<2^w → base+(start+cap+cap)/w+1<2^w →
    ∃ t,let z:=run P ω a t
      z.pc=entry+2138 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b st.1 (keyOf σ m i group))).toNat ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j< frames ∨ jobs+(d+1)*(4*q+2)≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      ∀ j≤ t,(run P ω a j).written⊆a.written∪region ∧
        spaceBits w (run P ω a j)≤ spaceBits w a+2*(d*(4*q+2))+142*w := by
  intro L b d q cap frames jobs group region st image ordinary fit long wide seedFits workFits signed small endFits heapFits
  have qq : 2≤ q := by dsimp [q,hashQ];omega
  have hw : 3≤ w := by omega
  have sl:=seed_limits_for_payload hw wide (by omega : 38≤ base) (hashPrime_prime b).pos
    (prime_interval b ordinary).2 seedFits workFits endFits heapFits
  have mul : hashPrime b*hashPrime b≤2^w := calc
    _ ≤ 2^q*2^q := Nat.mul_le_mul (prime_interval b ordinary).2 (prime_interval b ordinary).2
    _ = 2^(q+q) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have limits : ProjectionLimits w d b base jobs frames :=
    ⟨sl.apart,ordinary,wide,by omega,mul,sl.count,sl.jobEnd,sl.jobCap,sl.frameEnd,sl.frameCap⟩
  let smallR:=a.written∪Finset.range 60
  obtain ⟨n,del,iE,oE,cE,bitE,seedE,hold,_⟩:=scanned_callback_layout site.scan ω a pc h head smallR
    ptr word heap depth counter scale root labelSize prime nonempty (by omega) (by omega)
    Finset.subset_union_left ((Finset.range_mono (by decide : 59≤60)).trans Finset.subset_union_right)
    wide (show d*(4*q+2)+4*q≤ cap by omega) signed endFits
  let e:=run P ω a n
  have code : ∀ j< scannedReplayArgs.length,P[e.pc+j]?=scannedReplayArgs[j]?.map Assignment.instr := by
    intro j hj
    rw [show e.pc=entry+66 from del.site]
    exact site.args j hj
  let f:=run P ω e 3
  obtain ⟨loc,mem,ins,out,cur,wr⟩:=reg_circuit P ω scannedReplayArgs e code
  change f.mem=regEval scannedReplayArgs e.mem at mem
  change f.written=e.written∪regCells scannedReplayArgs at wr
  have cells : regCells scannedReplayArgs=({40,58}:Finset ℕ) := by decide
  have keep (j : ℕ) (hj : j≠40) (hk : j≠58) : f.mem j=e.mem j := by
    rw [mem];apply regEval_preserves;rw [cells];simp [hj,hk]
  have val (j : ℕ) (hj : j≠40) (hk : j≠58) := congrArg BitVec.toNat (keep j hj hk)
  have args : JobLoopRegs f d q base jobs frames (hashPrime b) := by
    obtain ⟨s,t,x,y,z,o,fr,p⟩:=del.registers
    exact ⟨(val 12 (by decide) (by decide)).trans s,(val 17 (by decide) (by decide)).trans t,
      (val 21 (by decide) (by decide)).trans x,(val 22 (by decide) (by decide)).trans y,
      (val 23 (by decide) (by decide)).trans z,(val 30 (by decide) (by decide)).trans o,
      (val 31 (by decide) (by decide)).trans fr,(val 32 (by decide) (by decide)).trans p⟩
  have bitF (k : ℕ) : readBit f.mem base k=readBit a.mem base k := by
    apply Eq.trans _ (bitE k)
    unfold readBit
    have lo : 60≤ base+k/w:=safe.trans (Nat.le_add_right ..)
    rw [keep _ (by omega) (by omega)]
  have imageF : HeaderImage f base start (countedCallbackFields (h:=cap) counterRecordSeed tail st) := by
    intro j hj
    apply Eq.trans _ ((bitE _).trans (image j hj))
    unfold readBit
    rw [keep _ (by have:=Nat.le_add_right base ((start+j)/w);omega) (by have:=Nat.le_add_right base ((start+j)/w);omega)]
  have vF : f.mem 40=packedLabelWord w σ m i v := by
    rw [mem]; change e.mem 42 ||| e.mem 42=_;rw [BitVec.or_self,hold 42 (by decide),lastLabel]
  have cF : (f.mem 58).toNat=c+1 := by
    rw [mem];change (e.mem 43+1).toNat=_
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
    rw [BitVec.toNat_add,show e.mem 43=_ from hold 43 (by decide),count,one]
    exact Nat.mod_eq_of_lt (by omega)
  have size : (keyOf σ m i group).length=L := by
    rw [key_width group]
    · simp [group,L,Nat.add_assoc]
    · intro x hx
      simp only [group,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|(⟨_,rfl⟩|rfl) <;> assumption
  have pcF : f.pc=entry+69 := by change f.pc=e.pc+3 at loc;rw [loc,show e.pc=entry+66 from del.site,Nat.add_assoc]
  obtain ⟨t,stop,value,iz,oz,cz,mask,charge⟩:=first_learned_group_from_record_masked site.replay ω f pcF st imageF
    ordinary wide safe seedFits workFits endFits heapFits ((val 24 (by decide) (by decide)).trans seedE)
    h u v goodH goodU goodV labelFit long fit ((keep 37 (by decide) (by decide)).trans del.label)
    ((keep 39 (by decide) (by decide)).trans ((hold 39 (by decide)).trans rep)) vF
    ((val 46 (by decide) (by decide)).trans del.codedWidth) ((val 45 (by decide) (by decide)).trans del.hashWidth)
    cF small size args limits
  have budget : f.written⊆smallR := by
    rw [wr,cells]; exact Finset.union_subset del.writes ((by decide : ({40,58}:Finset ℕ)⊆Finset.range 60).trans Finset.subset_union_right)
  refine ⟨n+(3+t),?_⟩
  dsimp only
  rw [run_add,run_add]
  refine ⟨stop,value,iz.trans (ins.trans iE),oz.trans (out.trans oE),cz.trans (cur.trans cE),fun j hj=>(mask j hj).trans (bitF j),?_⟩
  intro j hj
  have cover : (run P ω a j).written ⊆ a.written∪region := by
    apply (run_written_mono P ω a hj).trans
    rw [run_add,run_add]
    apply (charge t le_rfl).trans
    intro x hx
    simp only [Finset.mem_union] at hx
    simp only [region,Finset.mem_union]
    rcases hx with (hx|hx)|hx
    · exact (Finset.mem_union.mp (budget hx)).elim Or.inl (fun h=> Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (Or.inl hx))
    · exact Or.inr (Or.inl (Or.inr hx))
  refine ⟨cover,counted_group_space (w:=w) (b:=b) (base:=base) (jobs:=jobs) (frames:=frames) (d:=d) (by omega) (cover.trans (Finset.union_subset_union_right ?_))⟩
  intro x hx
  simp only [region,Finset.mem_union,Finset.mem_insert] at hx
  have bound:=counted_group_footprints w b base jobs frames d
  rcases hx with ((rfl|rfl|ht)|ht)|ht
  · exact Finset.mem_union_left _ (by decide : 37∈Finset.range 60)
  · exact Finset.mem_union_left _ (by decide : 56∈Finset.range 60)
  · exact bound.1 ht
  · exact bound.2 ht
  · exact Finset.mem_union_left _ ht

end ExactPatternStream.HashProof
end

open ExactPatternStream
open ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem solution {P : Program} {w base entry σ m i c start tail R : ℕ}
    (site : ScannedLearnedAt P entry) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (h u v : Label) (goodH : Coded σ m i h) (goodU : Coded σ m i u) (goodV : Coded σ m i v)
    (ptr : a.mem 1=BitVec.ofNat w start) (word : (a.mem 2).toNat=w) (heap : (a.mem 3).toNat=base)
    (depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2))) (counter : a.mem 12=BitVec.ofNat w c)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)) (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (labelSize : (a.mem 36).toNat=levelBits σ m i) (prime : (a.mem 32).toNat=hashPrime (hashB σ m))
    (head : a.mem 37=packedLabelWord w σ m i h) (rep : a.mem 39=packedLabelWord w σ m i u)
    (lastLabel : a.mem 42=packedLabelWord w σ m i v) (count : (a.mem 43).toNat=c)
    (nonempty : 1≤ σ) (labelFit : levelBits σ m i≤ w) (safe : 60≤ base) :
    let L:=(c+2)*levelBits σ m i
    let b:=hashB σ m
    let d:=hashRounds L b
    let q:=hashQ b
    let cap:=countHashBits σ m i c
    let frames:=start+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    let group:=h::(List.replicate c u++[v])
    let region:=insert 37 (insert 56 (groupStartCells w base jobs frames d q)) ∪
      projectionGroupCells w b base jobs frames d ∪ Finset.range 60
    ∀ st : CountedFieldState (HSeed L b) (levelBits σ m i) c R,
    HeaderImage a base start (countedCallbackFields (h:=cap) counterRecordSeed tail st) →
    4≤ b → b≤ w → b< L → 4*q+2≤ w → q*(2*d)≤ cap →
    d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ cap → 2*(L+b+4)<2^w → 2*(c+1)<2^w →
    start+cap+cap<2^w → base+(start+cap+cap)/w+1<2^w →
    ∃ t,let z:=run P ω a t
      z.pc=entry+2138 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b st.1 (keyOf σ m i group))).toNat ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j< frames ∨ jobs+(d+1)*(4*q+2)≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      ∀ j≤ t,(run P ω a j).written⊆a.written∪region ∧
        spaceBits w (run P ω a j)≤ spaceBits w a+2*(d*(4*q+2))+142*w :=
  @ExactPatternStream.HashProof.first_learned_from_scan_masked P w base entry σ m i c start tail R site ω a pc h u v goodH goodU goodV ptr word heap depth counter scale root labelSize prime head rep lastLabel count nonempty labelFit safe
