-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.open_long_entry
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:49:14.710741+00:00
-- url     : https://prove2.me/submissions/1717166e-b662-4cf3-901c-e2685b82805b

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

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.refl {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    Reach Q ω c c := ⟨0,rfl⟩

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

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankEncoding -/
section
namespace ExactPatternStream.HashProof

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

/- Stage.ProjectionJobDriverWorkspace -/
section
namespace ExactPatternStream.HashProof

theorem projection_job_interval_fits (q d i : Nat) (inRange : i≤ d) :
    i*(4*q+2)+(4*q+2) ≤ (d+1)*(4*q+2) := by
  rw [←Nat.succ_mul i (4*q+2)]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ inRange)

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

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelPause -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem pause_label_append (pre post : Program) : PauseLabelAt (pre++pauseLabelCode++post) pre.length := by
  let a:=pauseLabelArgs.map Assignment.instr
  let b:=putFieldCode
  let e:Program:=[.bor 12 19 19]
  have al : a.length=14 := rfl
  have bl : b.length=26 := rfl
  constructor
  · intro j hj
    simpa only [a,b,e,pauseLabelCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(e++post)) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) e post 0 (show 0 < e.length by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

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

theorem seed_slot_append (pre post : Program) : SeedSlotAt (pre++seedSlotCode++post) pre.length := by
  let a:=seedLoadArgs.map Assignment.instr
  let b:=getFieldCode
  let c:=seedStoreArgs.map Assignment.instr
  have al : a.length=4 := rfl
  have bl : b.length=16 := rfl
  have cl : c.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using inline_append pre a (b++(c++(putFieldCode++post))) j (al ▸ h)
  · intro j h
    have item:=inline_append (pre++a) b (c++(putFieldCode++post)) j (bl ▸ h)
    rw [List.length_append,al] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item
  · intro j h
    have item:=inline_append (pre++a++b) c (putFieldCode++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using item
  · intro j h
    have item:=inline_append (pre++a++b++c) putFieldCode post j h
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item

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

theorem seed_clear_append (pre post : Program) : SeedClearAt (pre++seedClearCode++post) pre.length := by
  let a:=seedClearArgs.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j h
    simpa only [seedClearCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a (putFieldCode++post) j (al ▸ h)
  · intro j h
    have atJ:=inline_append (pre++a) putFieldCode post j h
    rw [List.length_append,al] at atJ
    simpa only [seedClearCode,a,List.append_assoc] using atJ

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

private theorem lemma92ProjectionSeedControl_seed_choose_append (pre post : Program) (body done : ℕ) :
    SeedChooseAt (pre++seedChooseCode body done++post) pre.length body done := by
  let a:=seedChooseOps.map Assignment.instr
  let tail : Program := [.bltz 35 body,.jmp done]
  have al : a.length=4 := rfl
  have endAt (j : ℕ) (h : j<2) : (pre++seedChooseCode body done++post)[pre.length+4+j]?=tail[j]? := by
    have pos:=inline_append (pre++a) tail post j (show j< tail.length from h)
    rw [List.length_append,al] at pos; simpa only [seedChooseCode,a,tail,List.append_assoc] using pos
  constructor
  · intro j h
    simpa only [seedChooseCode,a,tail,List.append_assoc,List.getElem?_map] using inline_append pre a (tail++post) j (al ▸ h)
  · exact endAt 0 (by decide)
  · exact endAt 1 (by decide)

private theorem lemma92ProjectionSeedControl_seed_next_append (pre post : Program) (loop : ℕ) :
    SeedNextAt (pre++seedNextCode loop++post) pre.length loop := by
  let a:=seedNextOps.map Assignment.instr
  have al : a.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedNextCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a ([.jmp loop]++post) j (al ▸ h)
  · have pos:=inline_append (pre++a) [.jmp loop] post 0 (show 0<1 from by decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp loop]:Program)[0]?=some (.jmp loop) from rfl] at pos
    simpa only [seedNextCode,a,List.append_assoc] using pos

theorem seed_loop_append (pre post : Program) (done : ℕ) :
    SeedLoopAt (pre++seedInitLoop pre.length done++post) pre.length done := by
  let a:=seedClearCode
  let b:=seedChooseCode (pre.length+37) done
  let c:=seedSlotCode
  let e:=seedNextCode pre.length
  have al : a.length=31 := rfl
  have ab : (pre++a++b).length=pre.length+37 := by rw [List.length_append,List.length_append,al]; rfl
  have abc : (pre++a++b++c).length=pre.length+91 := by rw [List.length_append,ab]; rfl
  constructor
  · simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using seed_clear_append pre (b++(c++(e++post)))
  · have pos:=lemma92ProjectionSeedControl_seed_choose_append (pre++a) (c++(e++post)) (pre.length+37) done
    rw [List.length_append,al] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=seed_slot_append (pre++a++b) (e++post)
    rw [ab] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=lemma92ProjectionSeedControl_seed_next_append (pre++a++b++c) post pre.length
    rw [abc] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos

theorem projection_seed_init_append (pre post : Program) (done : ℕ) :
    ProjectionSeedInitAt (pre++projectionSeedInitCode pre.length done++post) pre.length done := by
  let a:=seedBeginOps.map Assignment.instr
  have al : a.length=6 := rfl
  constructor
  · intro j h
    simpa only [a,projectionSeedInitCode,List.append_assoc,List.getElem?_map] using inline_append pre a (seedInitLoop (pre.length+6) done++post) j (al ▸ h)
  · have pos:=seed_loop_append (pre++a) post done
    rw [List.length_append,al] at pos; simpa only [a,projectionSeedInitCode,List.append_assoc] using pos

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

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem projection_group_start_append (pre post : Program) :
    ProjectionGroupStartAt (pre++projectionGroupStartCode pre.length++post) pre.length := by
  let a:=projectionSeedInitCode pre.length (pre.length+106)
  let b:=emptyParserOps.map Assignment.instr
  have al : a.length=106 := rfl
  have bl : b.length=2 := rfl
  constructor
  · simpa only [projectionGroupStartCode,a,b,List.append_assoc] using
      projection_seed_init_append pre (b++pauseLabelCode++post) (pre.length+106)
  · intro j hj
    have h:=inline_append (pre++a) b (pauseLabelCode++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,List.getElem?_map] using h
  · have h:=pause_label_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,Nat.add_assoc] using h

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

/- Stage.StackPaddingLoop -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem pad_zero_digit (k N : ℕ) : cellDigit (pack k N (0,0))=1 := by
  simp [cellDigit,pack]

end ExactPatternStream.CounterProof
end

/- Stage.ProjectionDormantRecords -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem SavedProjectionAt.park {w d b base jobs frames : Nat} {c : Config w} {s : ProjectionParserWords}
    (saved : SavedProjectionAt c d b base jobs frames s) : DormantProjectionAt c d b base jobs frames s :=
  ⟨c,saved,by intros; rfl⟩

theorem DormantProjectionAt.during {w d b base jobs frames : Nat} {c e : Config w} {s : ProjectionParserWords}
    (stored : DormantProjectionAt c d b base jobs frames s)
    (stable : ∀ j,frames ≤ j → j < jobs+(d+1)*(4*hashQ b+2) → readBit e.mem base j=readBit c.mem base j) :
    DormantProjectionAt e d b base jobs frames s := by
  obtain ⟨old,image,prior⟩:=stored
  exact ⟨old,image,fun j lo hi=>(stable j lo hi).trans (prior j lo hi)⟩

end ExactPatternStream.HashProof
end

/- Stage.LongChildProjection -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof

theorem LongChildArgs.frame {w σ m i c base start : ℕ} {a e : Config w} {x : Label}
    (h : LongChildArgs a σ m i c base start x) (keep : ∀ j<48,e.mem j=a.mem j) :
    LongChildArgs e σ m i c base start x := by
  constructor <;> rw [keep _ (by decide)] <;>
    first | exact h.ptr | exact h.word | exact h.heap | exact h.depth | exact h.count | exact h.prime |
      exact h.scale | exact h.root | exact h.wid | exact h.label

end ExactPatternStream.HashProof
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

/- Stage.TextPassMeaning -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader

theorem ParkedWorkBits.recover {w σ m i c base start : ℕ} {ss : List (ℕ×ℕ)} {xs : List Label}
    {work : Fin (countHashBits σ m i c)→Bool} (store : ParkedWorkBits w σ m i c base start ss xs work)
    (a : Config w) (now : HeaderImage a base (start+countHashBits σ m i c) (List.ofFn work))
    (capacity : childProjectionEnd σ m i c start≤ start+2*countHashBits σ m i c) :
    ParkedChild a σ m i c base start ss xs := by
  obtain ⟨d,park,prior⟩:=store
  apply park.during
  intro pos lower upper
  let h:=countHashBits σ m i c
  change start+h≤ pos at lower
  change pos< childProjectionEnd σ m i c start at upper
  let j:=pos-(start+h)
  have off : pos=start+h+j := by dsimp [j];omega
  have inside : j<(List.ofFn work).length := by simp only [List.length_ofFn];change j< h;dsimp [j];change _≤ start+2*h at capacity;omega
  rw [off]
  exact (now j inside).trans (prior j inside).symm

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

/- Stage.LongChildInitialize -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof ImplementationProof SoundProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem start_group_from_seed_field {P : Program} {w L b base seeds cap entry : ℕ}
    (site : ProjectionGroupStartAt P entry) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (seed : HSeed L b)
    (im : ProjectionSeedsAt a base seeds (hashQ b) (counterSeedRow seed))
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
    let row:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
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
  obtain ⟨n,loc,heap,inE,outE,coinE,saved,used⟩:=run_projection_seed_init_framed site.seed ω a pc (counterSeedRow seed) sl (seed_row_modulus seed) im args seedBase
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
  have rowEq : row=List.ofFn (counterSeedRow seed) := by rw [show row=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val)) from rfl,List.map_ofFn]; rfl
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
end

/- Stage.LongChildScannedRestart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem scanned_fresh_group_append (pre post : Program) :
    ScannedFreshGroupAt (pre++scannedFreshGroupCode pre.length++post) pre.length := by
  let a:=scannedGroupCode
  let b:=(hashRoundCountCode.take 21).map (offsetInstr (pre.length+34))
  let c:=scannedBankOps.map Assignment.instr
  let g:=projectionGroupStartCode (pre.length+65)
  have al:a.length=34 := rfl
  have bl:b.length=21 := rfl
  have cl:c.length=10 := rfl
  have atA:(pre++a).length=pre.length+34 := by rw [List.length_append,al]
  have atB:(pre++a++b).length=pre.length+55 := by rw [List.length_append,atA,bl]
  have atC:(pre++a++b++c).length=pre.length+65 := by rw [List.length_append,atB,cl]
  constructor
  · intro j hj
    simpa only [scannedFreshGroupCode,a,b,c,g,List.append_assoc] using inline_append pre a (b++c++g++post) j (al ▸ hj)
  · have h:=atBoundary_append (pre++a) hashRoundCountCode (c++g++post) 21 (by decide)
    rw [atA] at h
    simpa only [a,b,c,g,scannedFreshGroupCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (g++post) j (cl ▸ hj)
    rw [atB] at h
    simpa only [a,b,c,g,scannedFreshGroupCode,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_group_start_append (pre++a++b++c) post
    rw [atC] at h
    simpa only [a,b,c,g,scannedFreshGroupCode,List.append_assoc] using h

theorem restart_scanned_long_group {w σ m i c base start : ℕ} (pre post : Program)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=pre.length) (safe : 60≤ base) (x : Label)
    (args : LongChildArgs a σ m i c base start x) (fit : ChildProjectionFits w σ m i c base start) :
    let b:=hashB σ m
    let L:=(c+2)*levelBits σ m i
    let h:=countHashBits σ m i c
    let d:=childProjectionDepth σ m i c
    let q:=hashQ b
    let Q:=pre++scannedFreshGroupCode pre.length++post
    ∀ seed : HSeed L b,
      q*(2*d)≤ h → d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ h → base+(start+h+h)/w+1<2^w →
      HeaderImage a base start (List.ofFn (counterRecordSeed (cap:=h) seed)) →
      let row:=(List.ofFn seed).map (fun t=>(t.1.val,t.2.val))
      ∃ clocks,let z:=run Q ω a clocks
        z.pc=pre.length+214 ∧ ParkedChild z σ m i c base start row [] ∧
        z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
        (∀ j,j< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ j →
          readBit z.mem base j=readBit a.mem base j) ∧
        (∀ j,60≤ j → j< base → z.mem j=a.mem j) ∧
        ∀ t≤ clocks,(run Q ω a t).written⊆a.written∪childProjectionCells w σ m i c base start := by
  intro b L h d q Q seed seedFits workFits addr img row
  let R:=childProjectionCells w σ m i c base start
  let site:=scanned_fresh_group_append pre post
  let clean : Config w:={a with written:=∅}
  let f:=run Q ω clean 34
  have pos : 0< b:=by have:=fit.limits.ordinary;dsimp [b];omega
  have atScan : ∀ j<34,Q[clean.pc+j]?=scannedGroupCode[j]? := by rw [show clean.pc=pre.length from pc];exact site.prep
  obtain ⟨pcF,lenF,widthF,ready,_,inF,outF,coinF,frameF,writesF⟩:=prepare_group_from_scanner ω clean atScan
    args.ptr args.word args.heap args.depth args.count args.scale args.root args.wid args.prime fit.alphabet pos
    (by have:=fit.endFit; change start+2*h< _;change start+h+h< _ at this;omega)
    (by have:=fit.key;change 2*(L+b+4)< _ at this;change L< _;omega)
  have fLoc : f.pc=pre.length+34:=pcF.trans (congrArg (·+34) pc)
  obtain ⟨n,pcG,rounds,inG,outG,coinG,frameG,writesG⟩:=inline_hash_round_count site.rounds ω f fLoc lenF widthF fit.key
  let g:=run Q ω f n
  let e:=run Q ω g 10
  have atBanks : ∀ j<10,Q[g.pc+j]?=scannedBankOps[j]?.map Assignment.instr:=by rw [show g.pc=pre.length+55 from pcG];exact site.banks
  obtain ⟨loc,banks,installed,_,inH,outH,coinH,frameH,writesH⟩:=install_scanned_banks ω g (a.mem 37) atBanks
    (ready.saved frameG) rounds fit.limits.wide fit.endFit fit.work
  have landed : e.pc=pre.length+65:=loc.trans (congrArg (·+10) pcG)
  have regE (j : ℕ) (lo : 60≤ j) : e.mem j=a.mem j:=by
    have exc : j∉regCells scannedBankOps:=fun hi=>(Finset.mem_range.mp ((by decide : regCells scannedBankOps⊆Finset.range 60) hi)).not_ge lo
    exact (frameH j exc).trans ((frameG j (by omega)).trans (frameF j (by omega)))
  have heapE (j : ℕ) : readBit e.mem base j=readBit a.mem base j:=by
    unfold readBit;rw [regE _ (safe.trans (Nat.le_add_right base (j/w)))]
  have actual : ProjectionSeedsAt e base start q (counterSeedRow seed) := by
    intro j jh
    have ok : j< h:=jh.trans_le seedFits
    have image:=img j (by simpa using ok)
    apply (heapE _).trans
    simpa only [List.getElem?_eq_getElem (by simpa using ok : j<(List.ofFn (counterRecordSeed (cap:=h) seed)).length),
      List.getElem_ofFn,Option.getD_some,counterRecordSeed] using image
  obtain ⟨u,stop,park,iz,oz,cz,mask,_,used⟩:=start_group_from_seed_field site.runGroup ω e landed seed actual
    fit.limits.ordinary fit.limits.wide (by omega) seedFits workFits fit.endFit addr installed.seed banks
  let z:=run Q ω e u
  have sum : run Q ω clean (34+(n+(10+u)))=z:=by rw [run_add,run_add Q ω f,run_add Q ω g]
  have lr : Finset.range 60⊆R:=Finset.subset_union_left
  have fb : f.written⊆R:=(writesF 34 le_rfl).trans (Finset.union_subset (Finset.empty_subset _)
    ((Finset.range_mono (by decide : 59≤60)).trans lr))
  have gb : g.written⊆R:=(writesG n le_rfl).trans (Finset.union_subset fb ((Finset.range_mono (by decide : 7≤60)).trans lr))
  have eb : e.written⊆R:=(writesH 10 le_rfl).trans (Finset.union_subset gb ((Finset.range_mono (by decide : 31≤60)).trans lr))
  have zb : z.written⊆R:=(used u le_rfl).trans (Finset.union_subset eb (counted_group_footprints ..).1)
  have rep (k : ℕ) : run Q ω a k=withPriorWrites a.written (run Q ω clean k) := by
    conv_lhs => rw [←show withPriorWrites a.written clean=a from by simp [clean,withPriorWrites]]
    exact run_prior Q ω _ _ _
  refine ⟨34+(n+(10+u)),?_⟩
  dsimp only
  rw [rep,sum]
  refine ⟨stop,park.park.during (by intros;rfl),iz.trans (inH.trans (inG.trans inF)),oz.trans (outH.trans (outG.trans outF)),
    cz.trans (coinH.trans (coinG.trans coinF)),fun j hj=>(mask j hj).trans (heapE j),?_,?_⟩
  · intro j lo hi
    have free : j∉R:=fun h=>(Finset.mem_union.mp h).elim (fun s=> Nat.not_lt_of_ge lo (Finset.mem_range.mp s))
      (caller_outside_projection (by omega) hi)
    change z.mem j=clean.mem j
    rw [←sum]
    exact run_mem_of_unwritten Q ω clean _ j (fun hj=> free (zb (sum ▸ hj)))
  · intro u hu
    rw [rep]
    exact Finset.union_subset (((run_written_mono Q ω clean hu).trans (sum ▸ zb)).trans Finset.subset_union_right) Finset.subset_union_left

end ExactPatternStream.HashProof
end

/- Stage.LongChildProtectedRestart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof CounterProof SoundProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem protected_long_restart {w σ m i c base start bank : ℕ} (pre post : Program)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=pre.length) (low : 60≤ bank) (safe : bank+48≤ base)
    (x : Label) (args : LongChildArgs a σ m i c base start x) (fit : ChildProjectionFits w σ m i c base start) :
    let b:=hashB σ m
    let L:=(c+2)*levelBits σ m i
    let cap:=countHashBits σ m i c
    let d:=childProjectionDepth σ m i c
    let q:=hashQ b
    let Q:=pre++protectedRestartCode bank pre.length++post
    ∀ seed : HSeed L b, q*(2*d)≤ cap → d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ cap →
    base+(start+cap+cap)/w+1<2^w →
    HeaderImage a base start (List.ofFn (counterRecordSeed (cap:=cap) seed)) →
    let row:=(List.ofFn seed).map (fun t=>(t.1.val,t.2.val))
    ∃ t,let z:=run Q ω a t
      z.pc=pre.length+310 ∧ ParkedChild z σ m i c base start row [] ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ j →
        readBit z.mem base j=readBit a.mem base j) ∧
      (∀ k<48,z.mem k=a.mem k) ∧ (∀ k<48,z.mem (bank+k)=a.mem k) ∧
      (∀ k,60≤ k → k< base → (k< bank ∨ bank+48≤ k) → z.mem k=a.mem k) ∧
      ∀ u≤ t,(run Q ω a u).written⊆a.written∪(Finset.Ico bank (bank+48)∪childProjectionCells w σ m i c base start) := by
  intro b L cap d q Q seed seedFits workFits addr image row
  let ps:=pre++childBankCopy 0 bank
  let body:=scannedFreshGroupCode (pre.length+48)
  let pe:=ps++body
  have lsave : (childBankCopy 0 bank).length=48 := by simp [childBankCopy]
  have lbody : body.length=214 := rfl
  have atS : ps.length=pre.length+48 := by simp only [ps,List.length_append,lsave]
  have atE : pe.length=pre.length+262 := by simp only [pe,List.length_append,atS,lbody]
  have qs : Q=ps++scannedFreshGroupCode ps.length++(childBankCopy bank 0++post) := by
    simp only [Q,ps,protectedRestartCode,List.length_append,lsave,List.append_assoc]
  have qe : Q=pe++childBankCopy bank 0++post := by simp only [Q,pe,ps,body,protectedRestartCode,List.append_assoc]
  have saveSite (j : ℕ) (hj : j<48) : Q[a.pc+j]?=(copyBank 0 bank 48)[j]?.map Assignment.instr := by
    have l:=inline_append pre (childBankCopy 0 bank) (body++childBankCopy bank 0++post) j (lsave ▸ hj)
    simpa only [Q,body,protectedRestartCode,childBankCopy,pc,List.append_assoc,List.getElem?_map] using l
  let s:=run Q ω a 48
  obtain ⟨loc,copied,same,si,so,sc,sw⟩:=copy_register_bank (src:=0) (dst:=bank) ω a (Or.inl (by omega)) saveSite
  have keep (j : ℕ) (hj : j<48) : s.mem j=a.mem j := same j (Or.inl (by omega))
  have heapS (j : ℕ) : readBit s.mem base j=readBit a.mem base j := by
    unfold readBit; rw [same _ (Or.inr (safe.trans (Nat.le_add_right ..)))]
  have enter : s.pc=ps.length := by rw [atS,←pc];exact loc
  have imS : HeaderImage s base start (List.ofFn (counterRecordSeed (cap:=cap) seed)):=fun j hj=>(heapS _).trans (image j hj)
  have rst:=restart_scanned_long_group ps (childBankCopy bank 0++post) ω s enter (by omega) x (args.frame keep) fit seed
    seedFits workFits addr imS
  change ∃ tm, let z:=run (ps++scannedFreshGroupCode ps.length++(childBankCopy bank 0++post)) ω s tm; _ at rst
  rw [←qs] at rst
  obtain ⟨t,stop,next,xi,xo,xc,mask,spare,used⟩:=rst
  let f:=run Q ω s t
  have exitPC : f.pc=pe.length := by change f.pc=ps.length+214 at stop;rw [stop,atS,atE]
  have restoreSite (j : ℕ) (hj : j<48) : Q[f.pc+j]?=(copyBank bank 0 48)[j]?.map Assignment.instr := by
    rw [exitPC,qe];simpa only [childBankCopy,List.getElem?_map] using
      inline_append pe (childBankCopy bank 0) post j (show j<(childBankCopy bank 0).length by simpa [childBankCopy] using hj)
  obtain ⟨atZ,back,sameZ,zi,zo,zc,zw⟩:=copy_register_bank (src:=bank) (dst:=0) ω f (Or.inr (by omega)) restoreSite
  let z:=run Q ω f 48
  have heapZ (j : ℕ) : readBit z.mem base j=readBit f.mem base j := by
    unfold readBit;rw [sameZ _ (Or.inr (by have:=Nat.le_add_right base (j/w);omega))]
  have sum : run Q ω a (48+(t+48))=z := by rw [run_add,run_add Q ω s]
  let R:=Finset.Ico bank (bank+48)∪childProjectionCells w σ m i c base start
  have savedCells : s.written⊆a.written∪R := by
    intro j hj
    rcases (sw j).mp hj with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr h))
  have coreCells : f.written⊆a.written∪R := (used t le_rfl).trans
    (Finset.union_subset savedCells (Finset.subset_union_right.trans Finset.subset_union_right))
  have allCells : z.written⊆a.written∪R := by
    intro j hj
    rcases (zw j).mp hj with h|h
    · exact coreCells h
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega : j<60))))
  refine ⟨48+(t+48),?_⟩
  dsimp only
  rw [sum]
  refine ⟨atZ.trans (by rw [exitPC,atE]),next.during (fun j _ _=> heapZ j),zi.trans (xi.trans si),
    zo.trans (xo.trans so),zc.trans (xc.trans sc),fun j hj=>(heapZ j).trans ((mask j hj).trans (heapS j)),?_,?_,?_,?_⟩
  · intro j hj
    have v:=back j hj; simp only [Nat.zero_add] at v
    exact v.trans ((spare (bank+j) (by omega) (by omega)).trans (by simpa using copied j hj))
  · intro j hj
    exact (sameZ _ (Or.inr (by omega))).trans ((spare (bank+j) (by omega) (by omega)).trans (by simpa using copied j hj))
  · intro j high bound outBank
    exact (sameZ j (Or.inr (by omega))).trans ((spare j high bound).trans (same j outBank))
  · intro u hu
    exact (run_written_mono Q ω a hu).trans (sum ▸ allCells)

end ExactPatternStream.HashProof
end

/- Stage.PatternPassNormalizeFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

theorem pattern_protect_at {Q : Program} {e : ℕ} {core : Program}
    (place : ∀ j<(patternProtect core).length,Q[e+j]?=(patternProtect core)[j]?) :
    PatternProtectAt Q e core:=by
  have sz : (patternProtect core).length=48+core.length+48:=by simp [patternProtect,Nat.add_assoc]
  let a:=(copyBank 0 408 48).map Assignment.instr
  let b:=(copyBank 408 0 48).map Assignment.instr
  have aL : a.length=48:=by simp [a]
  have abL : (a++core).length=48+core.length:=by simp [a]
  constructor
  · intro j hj
    have get:=place j (sz ▸ (by omega))
    change _=(a++core++b)[j]? at get
    rw [List.append_assoc,List.getElem?_append_left (by omega)] at get
    simpa only [a,List.getElem?_map] using get
  · intro j hj
    have get:=place (48+j) (sz ▸ (by omega))
    change _=(a++core++b)[48+j]? at get
    rw [List.append_assoc,List.getElem?_append_right (by omega),aL,Nat.add_sub_cancel_left,List.getElem?_append_left hj] at get
    simpa only [Nat.add_assoc] using get
  · intro j hj
    have get:=place (48+core.length+j) (sz ▸ (by omega))
    change _=(a++core++b)[48+core.length+j]? at get
    rw [List.getElem?_append_right (by omega),abL,Nat.add_sub_cancel_left] at get
    simpa only [b,List.getElem?_map,Nat.add_assoc] using get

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

/- Stage.PatternPassNormalize -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

theorem normalize_root_row {w e base bank width depth : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e) (site : PatternProtectAt Q e shortResetTail)
    (safe : 512≤ base) (word : (a.mem 25).toNat=w) (heap : (a.mem 26).toNat=base)
    (size : (a.mem 27).toNat=width) (off : (a.mem 30).toNat=bank) (height : (a.mem 31).toNat=depth) (fits : width+3≤ w) :
    let root:=bank+depth*width
    let cells:=putFieldCells base root w∪{42}
    root<2^w → base+root/w+1<2^w →
    ∃ t,let z:=run Q ω a t
      z.pc=e+132 ∧ (∀ j,readBit z.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ i,i < base → (i < 408 ∨ 456≤ i) → z.mem i=a.mem i) ∧ z.written⊆a.written∪(Finset.range 456∪cells):=by
  intro root cells upper cap
  apply pattern_protect_run ω a pc site safe cells
    (fun z=>∀ j,readBit z.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j)
    (fun rel same j=>(same j).trans (rel j))
  intro b loc keep
  have hx (j : ℕ) : readBit b.mem base j=readBit a.mem base j:=by
    have high : 512≤ base+j/w:=safe.trans (Nat.le_add_right ..)
    rw [readBit,keep _ (Or.inr (by omega))];rfl
  obtain ⟨p,_,mask,inp,out,coin,frame,charge⟩:=reset_counter_alpha ω b
    (fun j hj=> by rw [loc];exact site.call j hj) (by omega)
    ((congrArg BitVec.toNat (keep 25 (by decide))).trans word) ((congrArg BitVec.toNat (keep 26 (by decide))).trans heap)
    ((congrArg BitVec.toNat (keep 27 (by decide))).trans size) ((congrArg BitVec.toNat (keep 30 (by decide))).trans off)
    ((congrArg BitVec.toNat (keep 31 (by decide))).trans height) fits upper cap
  refine ⟨36,p.trans (congrArg (·+36) loc),?_,inp,out,coin,?_,charge 36 le_rfl⟩
  · intro j;rw [mask,hx]
  · intro j low high
    apply frame
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    have aR:=Nat.le_add_right base (root/w)
    dsimp only [root] at *
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizeLong -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem normalize_long_size (e : ℕ) : (normalizeLongCode e).length=442:=by
  simp only [normalizeLongCode,patternProtect,protectedRestartCode,List.length_append,List.length_map,copyBank_length]
  rfl

theorem normalize_long_row {w σ m i c base start bank width : ℕ} (pre post : Program)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=pre.length) (safe : 512≤ base)
    (x : Label) (args : LongChildArgs a σ m i c base start x) (fit : ChildProjectionFits w σ m i c base start)
    (word : (a.mem 25).toNat=w) (area : (a.mem 26).toNat=base) (size : (a.mem 27).toNat=width)
    (atBank : (a.mem 30).toNat=bank) (atDepth : (a.mem 31).toNat=Nat.clog 2 (c+2)) (room : width+3≤ w) :
    let cap:=countHashBits σ m i c
    let dep:=childProjectionDepth σ m i c
    let b:=hashB σ m
    let q:=hashQ b
    let root:=bank+Nat.clog 2 (c+2)*width
    let pcs:=childProjectionCells w σ m i c base start
    let cells:=Finset.range 456∪(putFieldCells base root w∪pcs)
    let e:=pre.length
    let Q:=pre++normalizeLongCode e++post
    ∀ seed : HSeed ((c+2)*levelBits σ m i) b, q*(2*dep)≤ cap → dep*(4*q+2)+4*q+(dep+1)*(4*q+2)≤ cap →
    base+(start+cap+cap)/w+1<2^w → start+cap+cap≤ bank → root<2^w → base+root/w+1<2^w →
    HeaderImage a base start (List.ofFn (counterRecordSeed (cap:=cap) seed)) →
    let seeds:=(List.ofFn seed).map (fun t=>(t.1.val,t.2.val))
    ∃ t,let z:=run Q ω a t
      z.pc=e+442 ∧ ParkedChild z σ m i c base start seeds [] ∧
      (∀ j,j< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ j →
        readBit z.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,(j<48 ∨ 60≤ j) → j< base → (j<408 ∨ 456≤ j) → z.mem j=a.mem j) ∧ z.written⊆a.written∪cells:=by
  intro cap dep b q root pcs cells e Q seed fits work bounded apart high addr seedImg seeds
  let mid:=pre++patternProtect shortResetTail
  have midLen : mid.length=e+132:=by simp only [mid,List.length_append];rfl
  have select : ∀ j<(patternProtect shortResetTail).length,Q[e+j]?=(patternProtect shortResetTail)[j]?:=by
    intro j hj;simpa only [e,Q,normalizeLongCode,List.append_assoc] using
      inline_append pre (patternProtect shortResetTail) (protectedRestartCode 408 (e+132)++post) j hj
  obtain ⟨t,pcD,bits,di,do',dc,df,dw⟩:=normalize_root_row ω a pc (pattern_protect_at select) safe word area size atBank atDepth room high addr
  let d:=run Q ω a t
  have atD : d.pc=mid.length:=pcD.trans midLen.symm
  have eq : Q=mid++protectedRestartCode 408 mid.length++post:=by rw [midLen];simp only [mid,Q,normalizeLongCode,List.append_assoc]
  have localArgs : LongChildArgs d σ m i c base start x:=args.frame (fun j hj=> df j (by omega) (by omega))
  have imageD : HeaderImage d base start (List.ofFn (counterRecordSeed (cap:=cap) seed)):=by
    intro u hu
    have bound : u< cap:=by simpa only [List.length_ofFn] using hu
    rw [bits,if_neg (by omega)]
    exact seedImg u hu
  obtain ⟨s,stop,park,zi,zo,zc,mask,low,_,save,charge⟩:=protected_long_restart (bank:=408) mid post ω d atD (by decide) (by omega)
    x localArgs fit seed fits work bounded imageD
  rw [←eq] at stop park zi zo zc mask low save charge
  let z:=run Q ω d s
  have full : run Q ω a (t+s)=z:=run_add ..
  have costD : d.written⊆a.written∪cells:=by
    apply dw.trans
    apply Finset.union_subset_union_right
    refine Finset.union_subset Finset.subset_union_left ?_
    refine Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_right) ?_
    exact ((by decide : ({42}:Finset ℕ)⊆Finset.range 456).trans Finset.subset_union_left)
  have costZ : z.written⊆a.written∪cells:=by
    apply (charge s le_rfl).trans
    apply Finset.union_subset costD
    apply Finset.union_subset
    · intro j hj
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2))
    · exact (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right
  refine ⟨t+s,?_⟩
  dsimp only
  rw [full]
  refine ⟨stop.trans (by rw [midLen]),park,fun j hj=>(mask j hj).trans (bits j),zi.trans di,zo.trans do',zc.trans dc,?_,costZ⟩
  intro j hj ha hb
  exact (hj.elim (low j) (fun lt=> save j lt ha hb)).trans (df j ha hb)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizedProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof PackedRAM

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem NormalizedCodeAt.split {Q code : Program} {e : ℕ} (h : NormalizedCodeAt Q e code) (pos : 0< code.length) :
    ∃ pre post,pre.length=e ∧ Q=pre++code++post:=by
  have at0:=h 0 pos
  rw [Nat.add_zero,List.getElem?_eq_getElem pos] at at0
  have inside:= (List.getElem?_eq_some_iff.mp at0).1.le
  have region : (Q.drop e).take code.length=code:=by
    apply List.ext_getElem?
    intro i
    by_cases ok : i< code.length
    · rw [List.getElem?_take_of_lt ok,List.getElem?_drop];exact h i ok
    · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
  refine ⟨Q.take e,(Q.drop e).drop code.length,by simp [Nat.min_eq_left inside],?_⟩
  have join : code++(Q.drop e).drop code.length=Q.drop e:=
    (congrArg (·++(Q.drop e).drop code.length) region.symm).trans (List.take_append_drop ..)
  rw [List.append_assoc,join,List.take_append_drop]

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizedImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

private theorem lemma92PatternPassNormalizedImage_normalized_tail {w start base width oldRoot : ℕ} (a d : Config w) (left : List Bool)
    (q : AlphaState) (done spare : Bool) (nonempty : 0< width)
    (image : HeaderImage a base start (left++(counterField width oldRoot++List.ofFn (counterAlphaFlags q done spare)))) :
    let root := start+left.length
    (∀ j,start≤ j → readBit d.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) →
    HeaderImage d base start (left++(counterField width 1++List.ofFn (counterAlphaFlags none done spare))) := by
  intro root writes
  obtain ⟨head,tail⟩ := (header_image_append_iff ..).mp image
  obtain ⟨_,flags⟩ := (header_image_append_iff ..).mp tail
  have len (digit : ℕ) : (counterField width digit).length=width := List.length_ofFn
  apply (header_image_append_iff ..).mpr
  refine ⟨?_,(header_image_append_iff ..).mpr ⟨?_,?_⟩⟩
  · intro j hj
    rw [writes (start+j) (Nat.le_add_right ..),if_neg (by dsimp [root];omega)]
    exact head j hj
  · intro j hj
    rw [len] at hj
    change readBit d.mem base (root+j)=_
    rw [writes (root+j) (by dsimp [root];omega),if_pos (by omega)]
    have bit : (1:ℕ).testBit j=decide (j=0) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using (Nat.testBit_one_eq_true_iff_self_eq_zero (i:=j))
    simp [counterField,List.getElem?_ofFn,hj,bit]
  · intro j hj
    simp only [List.length_ofFn] at hj
    rw [len]
    change readBit d.mem base (root+width+j)=_
    rw [writes (root+width+j) (by dsimp [root];omega)]
    by_cases low : j<3
    · rw [if_pos (by omega),decide_eq_false (by omega)]
      interval_cases j <;> rfl
    · rw [if_neg (by omega)]
      have val := flags j (by simpa only [List.length_ofFn] using hj)
      rw [len] at val
      interval_cases j <;> first | contradiction | exact val | omega

theorem normalized_work_image {w cap width base start oldRoot : ℕ} (a d : Config w)
    (seed old : Fin cap→Bool) (middle : List Bool) (q : AlphaState) (done spare : Bool)
    (pos : 0< width) :
    let packed:=fun (work : Fin cap→Bool) (digit : ℕ) (alpha : AlphaState)=>
      List.ofFn seed++(List.ofFn work++(middle++(counterField width digit++List.ofFn (counterAlphaFlags alpha done spare))))
    let root:=start+cap+cap+middle.length
    HeaderImage a base start (packed old oldRoot q) →
    (∀ j,j< start+cap ∨ start+cap+cap≤ j → readBit d.mem base j=
      if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) →
    ∃ work,HeaderImage d base start (packed work 1 none):=by
  intro packed root image writes
  let work:=fun j : Fin cap=> readBit d.mem base (start+cap+j.val)
  obtain ⟨before,rest⟩:=(header_image_append_iff ..).mp image
  obtain ⟨_,tail⟩:=(header_image_append_iff ..).mp rest
  simp only [List.length_ofFn] at tail
  refine ⟨work,(header_image_append_iff ..).mpr ⟨?_,(header_image_append_iff ..).mpr ⟨?_,?_⟩⟩⟩
  · intro j hj
    have h : j< cap:=by simpa only [List.length_ofFn] using hj
    rw [writes _ (Or.inl (by omega)),if_neg (by dsimp [root];omega)]
    exact before j hj
  · intro j hj
    have h : j< cap:=by simpa only [List.length_ofFn] using hj
    simp only [List.length_ofFn,List.getElem?_ofFn,dif_pos h,Option.getD_some,work]
  · simp only [List.length_ofFn]
    exact lemma92PatternPassNormalizedImage_normalized_tail a d middle q done spare pos tail (fun j ge=> writes j (Or.inr ge))

theorem normalized_counted_work {w cap bits c width base start digit : ℕ} (a d : Config w)
    (seed old : Fin cap→Bool) (u v : Fin bits→Bool) (q : TriggerState c) (r t : Fin (c+2))
    (waits : List ℕ) (alpha : AlphaState) (done spare : Bool) (pos : 0< width) :
    let head:=fun work=> counterRecordPrefix cap bits c seed work u v q r t
    let bytes:=fun work root pred=> head work++counterFields width (waits++[root])++List.ofFn (counterAlphaFlags pred done spare)
    let bank:=start+(head old).length
    let root:=bank+waits.length*width
    HeaderImage a base start (bytes old digit alpha) →
    (∀ j,j< start+cap ∨ start+cap+cap≤ j → readBit d.mem base j=
      if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) →
    ∃ work,HeaderImage d base start (bytes work 1 none):=by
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
  obtain ⟨work,data⟩:=normalized_work_image a d seed old middle alpha done spare pos (shape .. ▸ image) (by simpa only [←off] using mask)
  exact ⟨work,by simpa only [shape] using data⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader

theorem group_record_work_image {w base start h width c : ℕ} {a : Config w}
    {seed work : Fin h→Bool} {u v : Fin width→Bool} {q : TriggerState c}
    {r t : Fin (c+2)} {rest : List Bool}
    (record : HeaderImage a base start (counterRecordPrefix h width c seed work u v q r t++rest)) :
    HeaderImage a base (start+h) (List.ofFn work) := by
  simp only [counterRecordPrefix,List.append_assoc] at record
  have tail:=(header_image_append_iff _ _ _).mp record |>.2
  simpa only [List.length_ofFn] using (header_image_append_iff _ _ _).mp tail |>.1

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

theorem GroupDecoded.long_image {σ m w n base start : ℕ} {seed : Seeds σ m} {L : Level}
    {xs : List Label} {pos : ℕ} {q : TriggerState L.c} {r : Fin (L.c+2)} {a : Config w} {bytes : List Bool}
    (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (long : hashB σ m<(L.c+2)*levelBits σ m L.i) (active : d.root≠0)
    (space : childProjectionEnd σ m L.i L.c start≤ start+2*countHashBits σ m L.i L.c) :
    let g : LongGroupTrace w σ m n L:=packedLongTrace seed L xs q r d.done d.spare
    bytes=g.image d.work pos ∧ ParkedChild a σ m L.i L.c base start g.row (xs.take pos) := by
  intro g
  have raw:=d.image
  rw [d.bytes] at raw
  refine ⟨?_,(d.activeLong long active).recover a (group_record_work_image raw) space⟩
  apply d.bytes.trans
  rw [groupRawImage,d.activeRoot active]
  simp only [g,groupRawFront,packedLongTrace,LongGroupTrace.image,LongGroupTrace.front,LongGroupTrace.slots,
    LongGroupTrace.pred,groupCounterState,List.map_take]

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenedGroup -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof GroupReader

set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

theorem GroupDecoded.opened_long {σ m w n base start : ℕ} {seed : Seeds σ m} {L : Level}
    {xs : List Label} {pos : ℕ} {q : TriggerState L.c} {r : Fin (L.c+2)} {a : Config w} {bytes : List Bool}
    (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (zero : d.root=0) (z : Config w) :
    let width:=slotBits (kCnt σ m) n
    let cap:=countHashBits σ m L.i L.c
    let root:=groupBankOffset σ m start L+Nat.clog 2 (L.c+2)*width
    (∀ j,j< start+cap ∨ start+cap+cap≤ j → readBit z.mem base j=
      if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) →
    let g : LongGroupTrace w σ m n L:=packedLongTrace seed L xs q r d.done d.spare
    ∃ work,HeaderImage z base start (g.image work pos):=by
  intro width cap root mask g
  have empty:=d.first zero
  have values : ((xs.map (cntOf σ m)).take pos)=[]:=by rw [←List.map_take,empty];rfl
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
  obtain ⟨work,full⟩:=normalized_counted_work a z hseed d.work u v q 0 r (List.replicate dt 0) none d.done d.spare
    (show 0< width from by simp [width,slotBits]) raw' (by
      simpa only [List.length_replicate,bank] using mask)
  refine ⟨work,?_⟩
  simpa only [g,packedLongTrace,LongGroupTrace.image,LongGroupTrace.front,LongGroupTrace.pred,LongGroupTrace.slots,empty,values,
    List.foldl_nil,emptySlotStack,pad_zero_digit,List.append_assoc] using full

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupReady -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader

theorem LongGroupTrace.bank_offset {σ m n w : ℕ} {L : Level} (g : LongGroupTrace w σ m n L) (start : ℕ) :
    g.bank start=groupBankOffset σ m start L:=group_record_bank ..

theorem LongGroupTrace.ready_from_scanner {σ m n w base start : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)
    (a : Config w) (pos : ℕ) (child : BitVec w) (img : ∃ work,HeaderImage a base start (g.image work pos))
    (park : ParkedChild a σ m L.i L.c base start g.row (g.children.take pos))
    (row : TextParsedRow σ m L.i L.c base start child a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) (fit : levelBits σ m L.i<2^w) : g.Ready base start pos a :=
  ⟨img,park,by rwa [g.bank_offset],by rw [←row.address];simp,row.word,row.heap,by rw [←row.depth];simp,
    by rw [←row.count];simp,row.prime,arity,row.scale,row.root,by rw [row.bits];simpa using Nat.mod_eq_of_lt fit,
    row.exponent,row.alphabet,row.indexCopy⟩

theorem GroupDecoded.long_ready {σ m w n base start : ℕ} {seed : Seeds σ m} {L : Level}
    {xs : List Label} {pos : ℕ} {q : TriggerState L.c} {r : Fin (L.c+2)} {a : Config w} {bytes : List Bool}
    (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (long : hashB σ m<(L.c+2)*levelBits σ m L.i) (active : d.root≠0)
    (geometry : childProjectionEnd σ m L.i L.c start≤ start+2*countHashBits σ m L.i L.c)
    (child : BitVec w) (row : TextParsedRow σ m L.i L.c base start child a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) (fit : levelBits σ m L.i<2^w) :
    let g : LongGroupTrace w σ m n L:=packedLongTrace seed L xs q r d.done d.spare
    g.Ready base start pos a := by
  obtain ⟨eqn,park⟩:=d.long_image long active geometry
  exact LongGroupTrace.ready_from_scanner _ a pos child ⟨d.work,eqn ▸ d.image⟩ park row stack arity fit

theorem GroupDecoded.immutable_seed {σ m w n base start : ℕ} {seed : Seeds σ m} {L : Level}
    {xs : List Label} {q : TriggerState L.c} {r : Fin (L.c+2)} {a : Config w} {bytes : List Bool}
    (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L xs q r a bytes) :
    HeaderImage a base start (List.ofFn (counterRecordSeed (cap:=countHashBits σ m L.i L.c)
      (levelSeed seed L.i ((L.c+2)*levelBits σ m L.i)))) := by
  have raw:=d.image
  rw [d.bytes] at raw
  simp only [groupRawImage,groupRawFront,counterRecordPrefix,List.append_assoc] at raw
  exact ((header_image_append_iff ..).mp raw).1

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenBounds -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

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

theorem open_long_args {w σ m base start : ℕ} {L : Level} {x : Label} {a : Config w}
    (row : TextParsedRow σ m L.i L.c base start (packedLabelWord w σ m L.i x) a.mem) (fit : levelBits σ m L.i<2^w) :
    LongChildArgs a σ m L.i L.c base start x:=
  ⟨by rw [←row.address];simp,row.word,row.heap,by rw [←row.depth];simp,by rw [←row.count];simp,row.prime,
    row.scale,row.root,by rw [row.bits];simpa using Nat.mod_eq_of_lt fit,row.incoming⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenLong -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader
set_option maxRecDepth 15000
set_option maxHeartbeats 1900000

theorem open_long_entry {w σ m n base start e pos : ℕ} {seed : Seeds σ m} {L : Level} {xs : List Label}
    {q : TriggerState L.c} {r : Fin (L.c+2)} {Q : Program} {bytes : List Bool} {a : Config w} {arena : Finset ℕ}
    (ω : ℕ→BitVec w) (x : Label) (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (long : hashB σ m<(L.c+2)*levelBits σ m L.i) (geometry : GroupOpenBounds w σ m n base start L arena)
    (pc : a.pc=(if d.root=0 then e else e+442)) (site : NormalizedCodeAt Q e (normalizeLongCode e))
    (row : TextParsedRow σ m L.i L.c base start (packedLabelWord w σ m L.i x) a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) :
    let g:=packedLongTrace (w:=w) (n:=n) seed L xs q r d.done d.spare
    ∃ b : Config w,Reach Q ω a b ∧ b.pc=e+442 ∧ GroupOpenFrame base start (countPayloadBits σ m n L.i L.c) arena a b ∧
      g.Ready base start pos b:=by
  intro g
  let width:=slotBits (kCnt σ m) n
  let cap:=countHashBits σ m L.i L.c
  let bank:=groupBankOffset σ m start L
  let root:=groupRootOffset σ m n start L
  have sep : start+cap+cap≤ bank:=by dsimp [bank,cap,groupBankOffset];omega
  have bottom : bank≤ root:=Nat.le_add_right ..
  have saved:=geometry.workFit long
  have endWork : childProjectionEnd σ m L.i L.c start≤ start+2*cap:=by
    dsimp only [childProjectionEnd,childProjectionJobs,childProjectionFrames]
    change _≤ cap at saved
    omega
  by_cases zero : d.root=0
  · obtain ⟨pre,post,loc,eq⟩:=site.split (by rw [normalize_long_size];decide)
    subst e
    subst Q
    let Q:=pre++normalizeLongCode pre.length++post
    have bound : base+(start+cap+cap)/w+1<2^w:=by
      have mono:=Nat.div_le_div_right (c:=w) (sep.trans bottom)
      have room:=geometry.addr
      change base+root/w+1< _ at room
      omega
    obtain ⟨u,exit,park,mask,inp,out,coin,regs,used⟩:=normalize_long_row pre post ω a (by simpa [zero] using pc)
      geometry.baseSafe x (open_long_args row geometry.labelFit) (geometry.longFit long)
      stack.ww stack.area stack.field stack.start stack.height geometry.tailFit (levelSeed seed L.i ((L.c+2)*levelBits σ m L.i))
      (geometry.seedFit long) saved bound sep geometry.high geometry.addr d.immutable_seed
    let b:=run Q ω a u
    have small (j : ℕ) (hj : j<48) : b.mem j=a.mem j:=regs j (Or.inl hj) (by have :=geometry.baseSafe;omega) (by omega)
    have outer (j : ℕ) (ext : j< start+cap ∨ start+cap+cap≤ j) :
        readBit b.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j:=
      mask j (ext.elim Or.inl (fun low=> Or.inr (endWork.trans (by omega))))
    have newImg:=d.opened_long zero b outer
    have parker : ParkedChild b σ m L.i L.c base start g.row (g.children.take pos):=by
      change ParkedChild b σ m L.i L.c base start g.row (xs.take pos)
      rw [d.first zero];exact park
    have ready:=LongGroupTrace.ready_from_scanner g b pos _ newImg parker (open_parsed_frame row small)
      (open_stack_frame stack small) ((congrArg BitVec.toNat (small 33 (by decide))).trans arity) geometry.labelFit
    refine ⟨b,⟨u,rfl⟩,exit,⟨inp,out,coin,?_,fun j _ apart lo hi=> regs j lo hi apart,?_⟩,ready⟩
    · apply used.trans (Finset.union_subset_union_right _)
      exact Finset.union_subset geometry.low (Finset.union_subset geometry.rootCells (geometry.workCells long))
    · intro j ext
      have ends:=open_root_end (σ:=σ) (m:=m) (n:=n) (start:=start) L
      change root+width+3≤ _ at ends
      rw [outer j (by omega),if_neg (by omega)]
  · refine ⟨a,Reach.refl ..,by simpa [zero] using pc,⟨rfl,rfl,rfl,Finset.subset_union_left,fun _ _ _ _ _=> rfl,fun _ _=> rfl⟩,?_⟩
    exact d.long_ready long zero endWork _ row stack arity geometry.labelFit

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader

theorem solution {w σ m n base start e pos : ℕ} {seed : Seeds σ m} {L : Level} {xs : List Label}
    {q : TriggerState L.c} {r : Fin (L.c+2)} {Q : Program} {bytes : List Bool} {a : Config w} {arena : Finset ℕ}
    (ω : ℕ→BitVec w) (x : Label) (d : GroupDecoded (n:=n) (base:=base) (start:=start) seed L (xs.take pos) q r a bytes)
    (long : hashB σ m<(L.c+2)*levelBits σ m L.i) (geometry : GroupOpenBounds w σ m n base start L arena)
    (pc : a.pc=(if d.root=0 then e else e+442)) (site : NormalizedCodeAt Q e (normalizeLongCode e))
    (row : TextParsedRow σ m L.i L.c base start (packedLabelWord w σ m L.i x) a.mem)
    (stack : PadParameters w (kCnt σ m) base (groupBankOffset σ m start L) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) a)
    (arity : (a.mem 33).toNat=L.c+2) :
    let g:=packedLongTrace (w:=w) (n:=n) seed L xs q r d.done d.spare
    ∃ b : Config w,Reach Q ω a b ∧ b.pc=e+442 ∧ GroupOpenFrame base start (countPayloadBits σ m n L.i L.c) arena a b ∧
      g.Ready base start pos b :=
  @ExactPatternStream.ImplementationProof.open_long_entry w σ m n base start e pos seed L xs q r Q bytes a arena ω x d long geometry pc site row stack arity
