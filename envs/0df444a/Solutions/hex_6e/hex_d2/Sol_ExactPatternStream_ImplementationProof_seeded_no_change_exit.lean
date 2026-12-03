-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.seeded_no_change_exit
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:49:46.24165+00:00
-- url     : https://prove2.me/submissions/c16c8087-4ff3-4222-af3f-df1f61be5568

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
import Theorems.hex_63.hex_d6.Thm_ExactPatternStream_ImplementationProof_first_cursor_from_public

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem step_of_completed {c : Config w} (h : IsCompleted Q c) : step Q ω c = c := by
  obtain ⟨⟨a, ha⟩, hin⟩ := h
  simp [step, ha, hin]

theorem run_of_completed {c : Config w} (h : IsCompleted Q c) (t : ℕ) : run Q ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih, step_of_completed Q ω h]

theorem completed_unique (c : Config w) {a b : ℕ}
    (ha : IsCompleted Q (run Q ω c a)) (hb : IsCompleted Q (run Q ω c b)) :
    run Q ω c a = run Q ω c b := by
  have h (u v : ℕ) (hu : IsCompleted Q (run Q ω c u)) (huv : u ≤ v) :
      run Q ω c v = run Q ω c u := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [run_add, run_of_completed Q ω hu]
  rcases le_total a b with hab | hba
  · exact (h a b ha hab).symm
  · exact h b a hb hba

theorem complete_iff (c d : Config w) :
    complete Q ω c = some d ↔ IsCompleted Q d ∧ ∃ t, run Q ω c t = d := by
  classical
  unfold complete
  split
  · rename_i h
    constructor
    · intro he
      have hd := Option.some.inj he
      exact ⟨hd ▸ Nat.find_spec h, Nat.find h, hd⟩
    · rintro ⟨hd,t,ht⟩
      congr 1
      exact (completed_unique Q ω c (Nat.find_spec h) (ht ▸ hd)).trans ht
  · rename_i h
    constructor
    · intro hnone; contradiction
    · rintro ⟨hd,t,ht⟩
      exact (h ⟨t, ht ▸ hd⟩).elim

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

theorem Reach.one {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : step Q ω a = b) : Reach Q ω a b := ⟨1,h⟩

theorem Reach.complete {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : Reach Q ω a b) (hb : IsCompleted Q b) : DynBrooks.complete Q ω a = some b :=
  (complete_iff Q ω a b).2 ⟨hb,h⟩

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

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end ExactPatternStream.MainProof
end

/- Stage.PackedBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_widths {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) :
    1 ≤ hashB σ m ∧ levelBits σ m 0 ≤ bigL σ m ∧
      (∀ i, 0 < i → levelBits σ m i ≤ 2 * hashB σ m) := by
  let A := Nat.clog 2 (m + σ)
  let L := bigL σ m
  let q := Nat.clog 2 L
  have ha : 0 < A := Nat.clog_pos (by decide) (by omega)
  have hL : 8 ≤ L := by dsimp [L,bigL]; omega
  have hq : 0 < q := Nat.clog_pos (by decide) (by omega)
  have hp : L ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hcnt : kCnt σ m ≤ q + 2 := by
    apply Nat.clog_le_of_le_pow
    change 4*L ≤ 2^(q+2)
    rw [pow_add]; omega
  have he : expBits σ m ≤ q+1 := by
    apply Nat.clog_le_of_le_pow
    change L+1 ≤ 2^(q+1)
    rw [pow_succ]; omega
  have hzero : Nat.clog 2 (σ+2) ≤ A+1 := by
    apply Nat.clog_le_of_le_pow
    have hpowA : m+σ ≤ 2^A := Nat.le_pow_clog (by decide : 1 < 2) (m+σ)
    change σ+2 ≤ 2^(A+1)
    rw [pow_succ]; omega
  change 1 ≤ 16*q ∧ levelBits σ m 0 ≤ L ∧ _
  refine ⟨by omega,?_,?_⟩
  · simp only [levelBits,if_true]; change _ ≤ 8*A; omega
  · intro i hi
    simp only [levelBits,if_neg (by omega : i≠0),bCnt]
    change 2+16*q+(kCnt σ m+1+expBits σ m) ≤ 2*(16*q)
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PrimeChoice -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream MainProof

theorem residualPrime_bounds (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    2^(4*bigL σ m) < (residualPrime n m σ : ℕ) ∧
      Real.logb 2 (residualPrime n m σ : ℕ) ≤ ((64*(k+1)+33 : ℕ):ℝ)*Real.logb 2 n := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hn2 : (2:ℝ)≤ n := by exact_mod_cast (show 2≤ n by omega)
  have hr := firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)
  refine ⟨hr.2.1,?_⟩
  have hnpos : 1≤ n := by omega
  have hdom : n≤ n^(k+1) := Nat.le_self_pow (by omega) n
  have hdom' : n^k≤ n^(k+1) := Nat.pow_le_pow_right hnpos (by omega)
  let elln := Nat.log 2 n + 1
  have hnExp : n≤2^elln := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hlog : Nat.clog 2 (m+σ) ≤ 1+elln*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^elln)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnExp _)
      _ = 2^(1+elln*(k+1)) := by rw [pow_add 2 1 (elln*(k+1)),pow_one,pow_mul]
  have he : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ,Nat.mul_comm] using hr.2.2
  have hp : (0:ℝ)<(residualPrime n m σ:ℕ) := by exact_mod_cast (residualPrime n m σ).property.pos
  have hlogp := Real.logb_le_logb_of_le h2 hp (show ((residualPrime n m σ:ℕ):ℝ)≤(2:ℝ)^(4*bigL σ m+1) by exact_mod_cast he)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogp
  have h1 : 1≤ Real.logb 2 n := by
    simpa [Real.logb_self_eq_one h2] using (Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) hn2)
  have hE : (elln:ℝ) ≤ 2*Real.logb 2 n := by
    dsimp [elln]
    push_cast
    have hl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
    linarith
  have ht : (Nat.clog 2 (m+σ):ℝ) ≤ 1+(elln:ℝ)*((k:ℝ)+1) := by exact_mod_cast hlog
  dsimp [bigL] at hlogp
  push_cast at hlogp ⊢
  nlinarith [mul_le_mul_of_nonneg_right hE (show 0≤(k:ℝ)+1 by positivity)]

end ExactPatternStream.ImplementationProof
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

end ExactPatternStream.PackedRAM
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

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

theorem packed_raw_label (w σ m a : ℕ) (ha : a < σ) :
    packedLabelWord w σ m 0 (.raw a) = BitVec.ofNat w a := by
  have fit : a < 2^levelBits σ m 0 :=
    ha.trans_le ((Nat.le_add_right σ 2).trans (Nat.le_pow_clog (by decide) (σ+2)))
  apply BitVec.eq_of_toNat_eq
  rw [packedLabelWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change (BitVec.ofBoolListBE ((List.range (levelBits σ m 0)).reverse.map fun j => a.testBit j)).toNat % 2^w = a % 2^w
  rw [PackedRAM.decode_reversed_test_bits fit]

theorem packed_guard_label (w σ m : ℕ) :
    packedLabelWord w σ m 0 .guard = BitVec.ofNat w σ := by
  have fit : σ < 2^levelBits σ m 0 :=
    (show σ< σ+2 by omega).trans_le (Nat.le_pow_clog (by decide) (σ+2))
  apply BitVec.eq_of_toNat_eq
  rw [packedLabelWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change (BitVec.ofBoolListBE ((List.range (levelBits σ m 0)).reverse.map fun j => σ.testBit j)).toNat % 2^w = σ % 2^w
  rw [PackedRAM.decode_reversed_test_bits fit]

end ExactPatternStream.MachineProof
end

/- Stage.SamplerRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92SamplerRAM_quotient_test {w : ℕ} (x p : BitVec w) (hp : 2≤ p.toNat) :
    ((x/p)-1).msb=decide (x.toNat < p.toNat) := by
  let q:=x.toNat/p.toNat
  have qdef : x/p=BitVec.ofNat w q := by apply BitVec.eq_of_toNat_eq; simp [q,BitVec.toNat_udiv,Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt x.isLt)]
  have hw : 0< w := by
    cases w with
    | zero => have h':=p.isLt; norm_num at h'; omega
    | succ w => omega
  have one : 1<2^w := Nat.one_lt_two_pow_iff.mpr hw.ne'
  rw [qdef]
  by_cases small : x.toNat < p.toNat
  · have z : q=0:=Nat.div_eq_of_lt small
    simp [z,small,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · have hq : 1≤ q :=(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_not_gt small)
    have lim : 2*q≤ x.toNat := (Nat.mul_le_mul_right q hp).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    rw [decide_eq_false small]
    change (BitVec.ofNat w q-BitVec.ofNat w 1).msb=false
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ one hq]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    have cap := x.isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega

theorem word_attempt {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1) :
    let x:=ω c.coinPos
    let ok:=decide (x.toNat<(c.mem 1).toNat)
    run sampleWord ω c 4=afterAttempt c x (if ok then 5 else 4) := by
  have test:=lemma92SamplerRAM_quotient_test (ω c.coinPos) (c.mem 1) hp
  by_cases h : (ω c.coinPos).toNat < (c.mem 1).toNat
  · rw [decide_eq_true h] at test
    simp [run,Function.iterate_succ_apply',step,sampleWord,pc,Config.assign,Function.update,afterAttempt,unit,BitVec.udiv_eq,test,h]
    exact test
  · rw [decide_eq_false h] at test
    simp [run,Function.iterate_succ_apply',step,sampleWord,pc,Config.assign,Function.update,afterAttempt,unit,BitVec.udiv_eq,test,h]
    exact test

theorem sampler_registers {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run sampleWord ω c t).written⊆c.written∪{3,4,5} := by
  apply run_within <;> first | exact Finset.subset_union_left | skip
  intro I hi
  simp only [sampleWord,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]

end ExactPatternStream.ImplementationProof
end

/- Stage.FieldSampler -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory DynBrooks MachineProof
open scoped ENNReal

theorem field_range (p w : ℕ) [NeZero p] (fit : p≤2^w) :
    Set.range (fieldWord p w fit)={x : BitVec w | x.toNat < p} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change (BitVec.ofNat w z.val).toNat < p
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((ZMod.val_lt z).trans_le fit)]; exact ZMod.val_lt _
  · intro hx; refine ⟨(x.toNat:ZMod p),?_⟩
    change BitVec.ofNat w _=x; rw [ZMod.val_natCast_of_lt hx,BitVec.ofNat_toNat]; simp

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MainProof

theorem seed_moduli_fit (k n m σ : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n) (hσ : σ ≤ n^k) :
    let w := (64*(k+2)+2)*ell n
    hashPrime (hashB σ m) < 2^w ∧ (residualPrime n m σ : ℕ) < 2^w := by
  dsimp only
  let e := ell n
  have ep : 1≤ e := ell_pos n
  have nle : n≤2^e := (lt_pow_ell n).le
  have pos : 1≤ n := by omega
  have mle : m≤ n^(k+1) := hmn.trans (Nat.le_self_pow (by omega) n)
  have sle : σ≤ n^(k+1) := hσ.trans (Nat.pow_le_pow_right pos (by omega))
  have clog : Nat.clog 2 (m+σ) ≤ 1+e*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      m+σ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^e)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nle _)
      _ = _ := by rw [pow_add 2 1 (e*(k+1)),pow_one,pow_mul]
  have large : bigL σ m ≤ 8*(1+e*(k+1)) := Nat.mul_le_mul_left _ clog
  have logSelf : Nat.clog 2 (bigL σ m) ≤ bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have qle : hashQ (hashB σ m) ≤ 8*bigL σ m := by unfold hashQ hashB; omega
  let X := 2^(hashQ (hashB σ m)-1)
  obtain ⟨r,hr,hlo,hhi⟩:=Nat.exists_prime_lt_and_le_two_mul X (by dsimp [X]; positivity)
  have hash : hashPrime (hashB σ m) ≤ 2^(hashQ (hashB σ m)+1) := calc
    _ ≤ r := Nat.find_min' _ ⟨hlo.le,hr⟩
    _ ≤ 2*X := hhi
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have res : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ'] using (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.2
  have cap : 8*bigL σ m+1 < (64*(k+2)+2)*e := by nlinarith
  dsimp [e] at cap
  exact ⟨hash.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    res.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedVectorInline -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92SeedVectorInline_test_prefix {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=0) (j : ℕ) (hj : j≤4) :
    run P ω (atBase b c) j = atBase b (run sampleWord ω c j) := by
  have h0 : P[b]?=some (.coin 3) := code 0 (by decide)
  have h1 : P[b+1]?=some (.udiv 4 3 1) := code 1 (by decide)
  have h2 : P[b+2]?=some (.sub 4 4 2) := code 2 (by decide)
  have h3 : P[b+3]?=some (.bltz 4 (b+5)) := code 3 (by decide)
  interval_cases j <;>
    simp [run,Function.iterate_succ_apply',step,atBase,Config.assign,sampleWord,pc,h0,h1,h2,h3,
      Nat.add_assoc]
  split <;> rfl

private theorem lemma92SeedVectorInline_field_attempt_inline {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1) :
    run P ω c 4=afterAttempt c (ω c.coinPos) (if (ω c.coinPos).toNat<(c.mem 1).toNat then b+5 else b+4) := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  have eqn := lemma92SeedVectorInline_test_prefix code ω c₀ rfl 4 le_rfl
  rw [lift,word_attempt ω c₀ rfl hp unit] at eqn
  rw [eqn]
  by_cases h : (ω c.coinPos).toNat<(c.mem 1).toNat <;>
    simp [c₀,atBase,afterAttempt,Config.assign,h]

private theorem lemma92SeedVectorInline_field_reject_inline {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1)
    (reject : (c.mem 1).toNat≤(ω c.coinPos).toNat) :
    run P ω c 5=afterAttempt c (ω c.coinPos) b := by
  have jump : P[b+4]?=some (.jmp b) := code 4 (by decide)
  rw [show 5=4+1 by rfl,run_succ,lemma92SeedVectorInline_field_attempt_inline code ω c pc hp unit,if_neg (Nat.not_lt_of_ge reject)]
  simp [step,afterAttempt,Config.assign,jump]

private theorem lemma92SeedVectorInline_attempt_foot {w b : ℕ} (c : Config w) (x : BitVec w) :
    (afterAttempt c x b).written ∪ {3,4,5} ⊆ c.written∪{3,4,5} := by
  intro a ha
  simpa [afterAttempt,Config.assign,Finset.mem_union,or_assoc,or_left_comm,or_comm] using ha

private theorem lemma92SeedVectorInline_within_attempt {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (j : ℕ) (hj : j≤4) :
    (run P ω c j).written ⊆ c.written ∪ {3,4,5} := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  have h := lemma92SeedVectorInline_test_prefix code ω c₀ rfl j hj
  rw [lift] at h
  rw [h]
  exact sampler_registers ω c₀ j

private theorem lemma92SeedVectorInline_run_field_until {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (t : ℕ) (c : Config w) (pc : c.pc=b)
    (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1)
    (no : ∀ j< t, (c.mem 1).toNat≤(ω (c.coinPos+j)).toNat)
    (yes : (ω (c.coinPos+t)).toNat<(c.mem 1).toNat) :
    let d:=run P ω c (5*t+4)
    d.pc=b+5 ∧ d.mem 3=ω (c.coinPos+t) ∧ d.coinPos=c.coinPos+t+1 ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀ a, a≠3 → a≠4 → d.mem a=c.mem a) ∧
      ∀ j≤5*t+4, (run P ω c j).written ⊆ c.written ∪ {3,4,5} := by
  induction t generalizing c with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at yes ⊢
    rw [lemma92SeedVectorInline_field_attempt_inline code ω c pc hp unit,if_pos yes]
    refine ⟨rfl,?_,rfl,rfl,rfl,?_,lemma92SeedVectorInline_within_attempt code ω c pc⟩
    · simp [afterAttempt,Config.assign]
    · intro a h3 h4; simp [afterAttempt,Config.assign,Function.update_of_ne,h3,h4]
  | succ t ih =>
    let c' := afterAttempt c (ω c.coinPos) b
    have step5 : run P ω c 5=c' :=
      lemma92SeedVectorInline_field_reject_inline code ω c pc hp unit (by simpa using no 0 (Nat.zero_lt_succ _))
    have one : c'.mem 1=c.mem 1 := by simp [c',afterAttempt,Config.assign]
    have two : c'.mem 2=1 := by simp [c',afterAttempt,Config.assign,unit]
    have idx (j : ℕ) : c'.coinPos+j=c.coinPos+(j+1) := by change c.coinPos+1+j=_; omega
    obtain ⟨q,val,pos,inn,out,mem,foot⟩:=ih c' rfl (one ▸ hp) two
      (fun j hj => by rw [idx,one]; exact no (j+1) (by omega)) (by rw [idx,one]; exact yes)
    have len : 5*(t+1)+4=5+(5*t+4) := by omega
    have main : run P ω c (5*(t+1)+4)=run P ω c' (5*t+4) := by rw [len,run_add,step5]
    simp only [main]
    refine ⟨q,?_,?_,inn,out,?_,?_⟩
    · simpa only [idx] using val
    · rw [pos,idx]
    · intro a h3 h4; rw [mem a h3 h4]
      simp [c',afterAttempt,Config.assign,Function.update_of_ne,h3,h4]
    · intro j hj
      by_cases small : j≤4
      · exact lemma92SeedVectorInline_within_attempt code ω c pc j small
      · have bound : c'.written∪{3,4,5} ⊆ c.written∪{3,4,5} := lemma92SeedVectorInline_attempt_foot c _
        rw [show j=5+(j-5) by omega,run_add,step5]
        exact (foot (j-5) (by omega)).trans bound

theorem inline_field_read {P : Program} {b p w : ℕ} [NeZero p] (code : HasFieldCode P b)
    (fit : p≤2^w) (hp : 2≤ p) (ω : Tape w) (c : Config w) (pc : c.pc=b)
    (modulus : (c.mem 1).toNat=p) (unit : c.mem 2=1)
    (x : ZMod p) (k : ℕ) (done : TapeDraw.readWord (fieldWord p w fit) (afterWords c.coinPos ω)=some (x,k)) :
    let steps:=5*(k-1)+4
    let d:=run P ω c steps
    d.pc=b+5 ∧ (d.mem 3).toNat=x.val ∧ d.coinPos=c.coinPos+k ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀ a, a≠3 → a≠4 → d.mem a=c.mem a) ∧
      ∀ j ≤ steps, (run P ω c j).written ⊆ c.written∪{3,4,5} := by
  obtain ⟨t,rfl,early,got⟩:=(TapeDraw.readWord_iff _ _ _ _).mp done
  rw [field_range] at early
  change ω (c.coinPos+t)=fieldWord p w fit x at got
  have value : (ω (c.coinPos+t)).toNat=x.val := by
    rw [got]; exact Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le fit)
  obtain ⟨q,hv,hpos,inn,out,mem,foot⟩:=lemma92SeedVectorInline_run_field_until code ω t c pc (modulus ▸ hp) unit
    (fun j hj => by rw [modulus]; exact Nat.le_of_not_gt (early j hj))
    (by rw [modulus,value]; exact ZMod.val_lt _)
  simp only [Nat.add_sub_cancel] 
  exact ⟨q,hv ▸ value,by omega,inn,out,mem,foot⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TriggerCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem eqWord_correct {w : ℕ} (x y : BitVec w) : eqWord x y=bitWord w (decide (x=y)) := by
  by_cases e : x=y
  · subst y; simp [eqWord,bitWord]
  · have nz : x ^^^ y ≠ 0#w := mt BitVec.xor_eq_zero_iff.mp e
    simp [eqWord,bitWord,BitVec.udiv_self,nz,e]

end ExactPatternStream.MachineProof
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

private theorem lemma92ClogRAM_pow_clog_cap {x : ℕ} (hx : 0< x) : 2^Nat.clog 2 x≤2*x := by
  cases e : Nat.clog 2 x with
  | zero => simp; omega
  | succ j =>
    have h : j< Nat.clog 2 x := by omega
    have hh:=Nat.pow_lt_of_lt_clog h
    rw [pow_succ]; omega

private theorem lemma92ClogRAM_clog_loop {w x : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (input : (c.mem 0).toNat=x) (hx : 0< x) (cap : 4*x<2^w) (j : ℕ) (hj : j≤ Nat.clog 2 x) :
    lemma92ClogRAM_ClogLoop (run clogCode ω c (3+5*j)) x j := by
  induction j with
  | zero => simp [lemma92ClogRAM_ClogLoop,run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc,input]
  | succ j ih =>
    let q:=run clogCode ω c (3+5*j)
    obtain ⟨pc',num,unit,pow,cnt⟩ := ih (by omega)
    change q.pc=3 at pc'
    change (q.mem 0).toNat=x at num
    change q.mem 1=1 at unit
    change q.mem 2=BitVec.ofNat w (2^j) at pow
    change q.mem 3=BitVec.ofNat w j at cnt
    have small : 2^j< x := Nat.pow_lt_of_lt_clog (by omega : j< Nat.clog 2 x)
    have value : (q.mem 2).toNat=2^j := by rw [pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have sign : (q.mem 2-q.mem 0).msb=true := by
      rw [signed_compare _ _ (by omega) (by omega),value,num,decide_eq_true small]
    have plus : q.mem 2+q.mem 2=BitVec.ofNat w (2^(j+1)) := by
      rw [pow,←BitVec.ofNat_add,pow_succ,Nat.mul_two]
    have next : q.mem 3+q.mem 1=BitVec.ofNat w (j+1) := by
      rw [cnt,unit,BitVec.ofNat_add]; rfl
    rw [unit] at next
    rw [show 3+5*(j+1)=(3+5*j)+5 by omega,run_add]
    change lemma92ClogRAM_ClogLoop (run clogCode ω q 5) x (j+1)
    simp [lemma92ClogRAM_ClogLoop,run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc',sign,num,plus,unit]
    exact next

theorem clog_machine {w x : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (input : (c.mem 0).toNat=x) (hx : 0< x) (cap : 4*x<2^w) :
    let k:=Nat.clog 2 x
    let d:=run clogCode ω c (3+5*k+3)
    d.pc=9 ∧ d.mem 2=BitVec.ofNat w (2^k) ∧ d.mem 3=BitVec.ofNat w k := by
  let k:=Nat.clog 2 x
  let q:=run clogCode ω c (3+5*k)
  obtain ⟨pc',num,unit,pow,cnt⟩:=lemma92ClogRAM_clog_loop ω c pc input hx cap k le_rfl
  change q.pc=3 at pc'
  change (q.mem 0).toNat=x at num
  change q.mem 2=BitVec.ofNat w (2^k) at pow
  change q.mem 3=BitVec.ofNat w k at cnt
  have lim : 2^k≤2*x := lemma92ClogRAM_pow_clog_cap hx
  have reached : x≤2^k := Nat.le_pow_clog (by decide) x
  have value : (q.mem 2).toNat=2^k := by rw [pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sign : (q.mem 2-q.mem 0).msb=false := by
    rw [signed_compare _ _ (by omega) (by omega),value,num,decide_eq_false reached.not_gt]
  dsimp only
  rw [run_add]
  change (run clogCode ω q 3).pc=9 ∧ (run clogCode ω q 3).mem 2=_ ∧ (run clogCode ω q 3).mem 3=_
  simp [run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc',sign]
  exact ⟨by simpa [k] using pow,cnt⟩

theorem clog_writes {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run clogCode ω c t).written⊆c.written∪Finset.range 5 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I hi
  simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [WritesWithin,Finset.mem_union]

end ExactPatternStream.MachineProof
end

/- Stage.ProbeCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

private theorem lemma92ProbeCircuit_probe_eval {w : ℕ} (m : ℕ→BitVec w) (one : m 8=1) :
    let z:=regEval probeOps m
    let eq:=eqWord (m 0) (m 1)
    z 10=m 3*(1-eq) ∧ z 1=m 1+(1-m 3)*(m 0-m 1) ∧ z 2=1+m 3*(m 2+eq-1) ∧ z 3=1 := by
  let eq := m 8 - ((m 0 ^^^ m 1)/(m 0 ^^^ m 1))
  have h10 : regEval probeOps m 10 = m 3*(m 8-eq) := rfl
  have h1 : regEval probeOps m 1 = m 1+(m 8-m 3)*(m 0-m 1) := rfl
  have h2 : regEval probeOps m 2 = m 8+m 3*(m 2+eq-m 8) := rfl
  have h3 : regEval probeOps m 3 = 1 := rfl
  simpa only [eq,one,eqWord] using And.intro h10 (And.intro h1 (And.intro h2 h3))

theorem probe_block {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (z : Config w)
    (code : ∀ i< probeOps.length,Q[z.pc+i]?=probeOps[i]?.map Assignment.instr)
    (enc : Label→BitVec w) (head u a : Label) (n : ℕ) (counting : Bool)
    (incoming : z.mem 0=enc a)
    (runSymbol : counting=true → z.mem 1=enc u) (cmp : counting=true → (enc a=enc u ↔ a=u))
    (count : counting=true → z.mem 2=BitVec.ofNat w n)
    (flag : z.mem 3=bitWord w counting) (one : z.mem 8=1) :
    let d:=run Q ω z probeOps.length
    let q:=if counting then Probe.counting head u n else .symbol head
    d.pc=z.pc+probeOps.length ∧ d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      d.written=z.written∪regCells probeOps ∧ d.mem 3=1 ∧
      match probeRead q a with
      | .counting _ s k => d.mem 10=0 ∧ d.mem 1=enc s ∧ d.mem 2=BitVec.ofNat w k
      | .fixed _ s k v => d.mem 10=1 ∧ d.mem 1=enc s ∧ d.mem 2=BitVec.ofNat w k ∧ z.mem 0=enc v
      | _ => False := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩:=reg_circuit Q ω probeOps z code
  obtain ⟨prom,sym,num,on⟩:=lemma92ProbeCircuit_probe_eval z.mem one
  dsimp only at prom sym num on ⊢
  refine ⟨pc,inp,out,coin,wr,by rw [mem];exact on,?_⟩
  rw [mem]
  have restore (x y : BitVec w) : y + (x-y) = x := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  cases counting with
  | false => simp [probeRead,prom,sym,num,incoming,flag,bitWord,restore]
  | true =>
    by_cases e : a=u <;>
      simp [probeRead,e,prom,sym,num,eqWord_correct,incoming,runSymbol rfl,cmp rfl,
        flag,bitWord,count rfl,BitVec.ofNat_add,restore] <;>
      exact BitVec.add_comm _ _

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_done_charge :
    regCells trainingDoneOps = ({1, 2, 3, 4, 5, 9, 10, 11, 12} : Finset ℕ) := by decide

private theorem lemma92TrainingProbeRAM_circuit_keep {w : ℕ} (ops : List Assignment) (m : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops m i = m i := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    have avoid : i ≠ op.dst ∧ i ∉ regCells ops := by
      simpa [regCells] using outside
    change regEval ops (op.apply m) i = m i
    rw [ih _ avoid.2]
    simp [Assignment.apply, avoid.1]

theorem training_done_inline {w p : ℕ} (Q : Program) (coins : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (digest : ℕ × ZMod p) (oldLocked : Bool)
    (enc : Label → BitVec w) (head u incomingLabel : Label) (count : ℕ) (counting : Bool)
    (code : ∀ j < trainingDoneOps.length,
      Q[z.pc + j]? = trainingDoneOps[j]?.map Assignment.instr)
    (incoming : z.mem 0 = enc incomingLabel)
    (runSymbol : counting = true → z.mem 1 = enc u)
    (cmp : counting = true → (enc incomingLabel = enc u ↔ incomingLabel = u))
    (num : counting = true → z.mem 2 = BitVec.ofNat w count) (flag : z.mem 3 = bitWord w counting)
    (savedHead : z.mem 6 = enc head) (one : z.mem 8 = 1) :
    let d := run Q coins z trainingDoneOps.length
    let q := if counting then Probe.counting head u count else .symbol head
    let r := trainSink a (q, digest, oldLocked) (.done incomingLabel)
    d.pc = z.pc + trainingDoneOps.length ∧
      d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      d.written = z.written ∪ regCells trainingDoneOps ∧
      (∀ j ∉ regCells trainingDoneOps, d.mem j = z.mem j) ∧
      d.mem 6 = enc head ∧ d.mem 3 = 1 ∧
      d.mem 4 = BitVec.ofNat w r.2.1.1 ∧
      d.mem 5 = BitVec.ofNat w r.2.1.2.val ∧
      d.mem 10 = bitWord w r.2.2 ∧
      match r.1 with
      | .counting g s n => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w n
      | .fixed g s n v => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w n ∧ d.mem 0 = enc v
      | _ => False := by
  let mid := run Q coins z probeOps.length
  have pre : ∀ j < probeOps.length, Q[z.pc + j]? = probeOps[j]?.map Assignment.instr := by
    intro j hj
    rw [code j (by simp [trainingDoneOps]; omega)]
    simp [trainingDoneOps, List.getElem?_append_left hj]
  obtain ⟨_, _, _, _, _, setFlag, law⟩ :=
    probe_block Q coins z pre enc head u incomingLabel count counting incoming runSymbol cmp num flag one
  change mid.mem 3 = 1 at setFlag
  obtain ⟨pc, mem, inp, out, coin, written⟩ := reg_circuit Q coins trainingDoneOps z code
  obtain ⟨_, midMem, _, _, _, _⟩ := reg_circuit Q coins probeOps z pre
  let d := run Q coins z trainingDoneOps.length
  have keep (j : ℕ) (hj : j ∉ regCells trainingDoneOps) : d.mem j = z.mem j :=
    congrFun mem j |>.trans (lemma92TrainingProbeRAM_circuit_keep _ _ _ hj)
  have progressed (j : ℕ) (h4 : j ≠ 4) (h5 : j ≠ 5) : d.mem j = mid.mem j := by
    rw [mem, midMem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval,
      Function.update_of_ne h4, Function.update_of_ne h5]
  have clear4 : d.mem 4 = 0 := by
    rw [mem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval]
  have clear5 : d.mem 5 = 0 := by
    rw [mem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval]
  have h6 : d.mem 6 = enc head := (keep 6 (by decide)).trans savedHead
  have h3 : d.mem 3 = 1 := (progressed 3 (by decide) (by decide)).trans setFlag
  dsimp only
  refine ⟨pc, inp, out, coin, written, keep, h6, h3, ?_⟩
  simp only [trainSink]
  refine ⟨clear4, by rw [ZMod.val_zero]; exact clear5, ?_⟩
  have dq : probeRead (if counting then Probe.counting head u count else .symbol head) incomingLabel =
      if counting then
        if incomingLabel = u then .counting head u (count+1) else .fixed head u count incomingLabel
      else .counting head incomingLabel 1 := by
    cases counting <;> simp [probeRead]
  change (match probeRead (if counting then Probe.counting head u count else .symbol head) incomingLabel with
    | .counting _ s k => mid.mem 10 = 0 ∧ mid.mem 1 = enc s ∧ mid.mem 2 = BitVec.ofNat w k
    | .fixed _ s k v => mid.mem 10 = 1 ∧ mid.mem 1 = enc s ∧ mid.mem 2 = BitVec.ofNat w k ∧ z.mem 0 = enc v
    | _ => False) at law
  rw [dq] at law ⊢
  have h10 := progressed 10 (by decide) (by decide)
  have h1 := progressed 1 (by decide) (by decide)
  have h2 := progressed 2 (by decide) (by decide)
  have h0 := keep 0 (by decide)
  cases counting with
  | false =>
    obtain ⟨off, symbol, n⟩ := law
    exact ⟨h10.trans off, h6, h1.trans symbol, h2.trans n⟩
  | true =>
    by_cases e : incomingLabel = u
    · simp only [if_true, if_pos e] at law ⊢
      obtain ⟨off, symbol, n⟩ := law
      exact ⟨h10.trans off, h6, h1.trans symbol, h2.trans n⟩
    · simp only [if_true, if_neg e] at law ⊢
      obtain ⟨on, symbol, n, v⟩ := law
      exact ⟨h10.trans on, h6, h1.trans symbol, h2.trans n, h0.trans v⟩

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeState -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_probe_frame {w : ℕ} (enc : Label → BitVec w) {c d : Config w}
    (q : Probe) (mem : ∀ j, j∈({0,1,2,3,6} : Finset ℕ) → d.mem j=c.mem j)
    (rep : trainingProbeRep enc c q) : trainingProbeRep enc d q := by
  have h0 := mem 0 (by decide)
  have h1 := mem 1 (by decide)
  have h2 := mem 2 (by decide)
  have h3 := mem 3 (by decide)
  have h6 := mem 6 (by decide)
  cases q <;> simpa only [trainingProbeRep,h0,h1,h2,h3,h6] using rep

private theorem lemma92TrainingProbeState_active_training_probe {w : ℕ} (enc : Label → BitVec w) (c : Config w)
    (q : Probe) (incoming : Label) (active : q.locked = false)
    (rep : trainingProbeRep enc c q) (cmp : trainingProbeComparison enc incoming q) :
    ∃ (head u : Label) (n : ℕ) (counting : Bool),
      q = (if counting then .counting head u n else .symbol head) ∧
      c.mem 6 = enc head ∧ c.mem 3 = bitWord w counting ∧
      (counting = true → c.mem 1 = enc u) ∧
      (counting = true → c.mem 2 = BitVec.ofNat w n) ∧
      (counting = true → (enc incoming = enc u ↔ incoming = u)) := by
  cases q with
  | first => exact False.elim rep
  | symbol head =>
    refine ⟨head,default,0,false,rfl,rep.1,rep.2,?_,?_,?_⟩ <;> intro h <;> cases h
  | counting head u n =>
    exact ⟨head,u,n,true,rfl,rep.1,rep.2.1,fun _ => rep.2.2.1,fun _ => rep.2.2.2,fun _ => cmp⟩
  | fixed h u n v =>
    simp [Probe.locked] at active

theorem training_probe_transition {w p : ℕ} (Q : Program) (coins : ℕ → BitVec w) (c : Config w)
    (a : ZMod p) (q : ProbeAcc p) (enc : Label → BitVec w) (incoming : Label)
    (code : ∀ j < trainingDoneOps.length, Q[c.pc+j]? = trainingDoneOps[j]?.map Assignment.instr)
    (label : c.mem 0 = enc incoming) (unit : c.mem 8 = 1) (active : q.1.locked = false)
    (rep : trainingProbeRep enc c q.1) (cmp : trainingProbeComparison enc incoming q.1) :
    let d := run Q coins c trainingDoneOps.length
    let r := trainSink a q (.done incoming)
    d.pc = c.pc + trainingDoneOps.length ∧
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      d.written = c.written ∪ regCells trainingDoneOps ∧
      (∀ j ∉ regCells trainingDoneOps, d.mem j = c.mem j) ∧
      trainingProbeRep enc d r.1 ∧
      d.mem 4 = BitVec.ofNat w r.2.1.1 ∧
      d.mem 5 = BitVec.ofNat w r.2.1.2.val ∧
      d.mem 10 = bitWord w r.2.2 := by
  obtain ⟨head,u,n,counting,eq,hd,flag,symbol,count,compare⟩ :=
    lemma92TrainingProbeState_active_training_probe enc c q.1 incoming active rep cmp
  obtain ⟨q₀,digest,locked⟩ := q
  change q₀ = (if counting then .counting head u n else .symbol head) at eq
  subst q₀
  let next := trainSink a ((if counting then Probe.counting head u n else .symbol head), digest, locked)
    (.done incoming)
  let d := run Q coins c trainingDoneOps.length
  obtain ⟨pc,inp,out,coin,writes,frame,_,setFlag,clear4,clear5,promote,result⟩ :=
    training_done_inline Q coins c a digest locked enc head u incoming n counting code label
      symbol compare count flag hd unit
  refine ⟨pc,inp,out,coin,writes,frame,?_,clear4,clear5,promote⟩
  change trainingProbeRep enc d next.1
  change (match next.1 with
    | .counting g s k => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w k
    | .fixed g s k v => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w k ∧ d.mem 0 = enc v
    | _ => False) at result
  cases eqn : next.1 with
  | first => rw [eqn] at result; exact False.elim result
  | symbol h => rw [eqn] at result; exact False.elim result
  | counting h s k =>
    rw [eqn] at result
    exact ⟨result.1,setFlag,result.2⟩
  | fixed h s k v =>
    rw [eqn] at result
    exact ⟨result.1,setFlag,result.2⟩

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

end ExactPatternStream.MachineProof
end

/- Stage.ClogInline -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem clog_io {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d:=run clogCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have one (z : Config w) : let d:=step clogCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos := by
    cases e : clogCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem := List.mem_of_getElem? e
      simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign] <;> split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    have ⟨a,b,d⟩:=one (run clogCode ω c t)
    rw [run_succ]; exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2⟩

theorem clog_register {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t a : ℕ)
    (outside : a∉({1,2,3,4} : Finset ℕ)) : (run clogCode ω c t).mem a=c.mem a := by
  have h1 : a≠1 := by rintro rfl; simp at outside
  have h2 : a≠2 := by rintro rfl; simp at outside
  have h3 : a≠3 := by rintro rfl; simp at outside
  have h4 : a≠4 := by rintro rfl; simp at outside
  have one (z : Config w) : (step clogCode ω z).mem a=z.mem a := by
    cases e : clogCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem:=List.mem_of_getElem? e
      simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign,Function.update_of_ne,h2,h3,h4,h1] <;> split <;> rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,one,ih]

theorem inline_clog {Q : Program} {base w x : ℕ} (code : AtBoundary Q clogCode base 9)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=base) (input : (c.mem 0).toNat=x)
    (pos : 0< x) (cap : 4*x<2^w) :
    ∃ d,Reach Q ω c d ∧ d.pc=base+9 ∧ d.mem 2=BitVec.ofNat w (2^Nat.clog 2 x) ∧
      d.mem 3=BitVec.ofNat w (Nat.clog 2 x) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written⊆c.written∪Finset.range 5 ∧ ∀ a, 4< a → d.mem a=c.mem a := by
  let c₀:={c with pc:=0}
  have lift : atBase base c₀=c := by cases c; simp_all [c₀,atBase]
  let t:=3+5*Nat.clog 2 x+3
  let z:=run clogCode ω c₀ t
  obtain ⟨endpc,pow,num⟩:=clog_machine ω c₀ rfl input pos cap
  obtain ⟨k,eqn,_⟩:=inline_to_halt code (by decide) (by decide) ω c₀ z ⟨t,rfl⟩ endpc
  rw [lift] at eqn
  obtain ⟨inp,out,cur⟩:=clog_io ω c₀ t
  refine ⟨atBase base z,⟨k,eqn⟩,congrArg (base+·) endpc,pow,num,inp,out,cur,
    clog_writes ω c₀ t,?_⟩
  intro a ha
  exact clog_register ω c₀ t a (by simp; omega)

end ExactPatternStream.MachineProof
end

/- Stage.PrimeSearchRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

namespace PrimeSearch
private theorem lemma92PrimeSearchRAM_zero_test {w : ℕ} (hw : 0< w) (v : BitVec w) (cap : 2*v.toNat<2^w) :
    (v-1).msb=decide (v.toNat=0) := by
  by_cases h : v.toNat=0
  · have ez : v=0 := BitVec.eq_of_toNat_eq (by simpa using h)
    simp [ez,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero h
    have ev : v=BitVec.ofNat w (k+1) := calc
      v = BitVec.ofNat w v.toNat := by rw [BitVec.ofNat_toNat]; simp
      _ = _ := congrArg (BitVec.ofNat w) ek
    have sub : v-1=BitVec.ofNat w k := by rw [ev,BitVec.ofNat_add]; simp
    rw [sub,decide_eq_false h]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^w)] <;> omega

private theorem lemma92PrimeSearchRAM_start {w x : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=0)
    (reg : (c.mem 1).toNat=x) (hw : 0< w) (cap : x+1<2^w) :
    lemma92PrimeSearchRAM_Candidate (run primeSearchCode ω c 2) (x+1) := by
  simp [lemma92PrimeSearchRAM_Candidate,run,Function.iterate_succ_apply',step,Config.assign,primeSearchCode,pc,
    BitVec.toNat_add,BitVec.toNat_one hw,reg,Nat.mod_eq_of_lt cap]

private theorem lemma92PrimeSearchRAM_beginTrial {w z : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Candidate c z)
    (hw : 0< w) (cap : 2<2^w) : lemma92PrimeSearchRAM_Trial (run primeSearchCode ω c 1) z 2 := by
  obtain ⟨pc,unit,val⟩:=h
  simp [lemma92PrimeSearchRAM_Trial,run,step,Config.assign,primeSearchCode,pc,unit,val,BitVec.toNat_add,BitVec.toNat_one hw,
    Nat.mod_eq_of_lt cap]

private theorem lemma92PrimeSearchRAM_branchTests {w z d : ℕ} (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z d)
    (hw : 0< w) (hd : 2≤ d) (le : d≤ z) (cap : 2*z<2^w) :
    ((c.mem 3-c.mem 4)-1).msb=decide (z=d) ∧ ((c.mem 3 % c.mem 4)-1).msb=decide (d∣z) := by
  obtain ⟨_,_,hz,hv⟩:=h
  have sub : (c.mem 3-c.mem 4).toNat = z-d := by
    have ord : c.mem 4≤ c.mem 3 := by rw [BitVec.le_def,hz,hv]; exact le
    rw [BitVec.toNat_sub_of_le ord,hz,hv]
  have md : (c.mem 3%c.mem 4).toNat = z%d := by simp [BitVec.toNat_umod,hz,hv]
  have modle := Nat.mod_le z d
  rw [lemma92PrimeSearchRAM_zero_test hw (c.mem 3-c.mem 4) (by omega),lemma92PrimeSearchRAM_zero_test hw (c.mem 3%c.mem 4) (by omega),sub,md]
  simp only [show z-d=0 ↔ z=d by omega,Nat.dvd_iff_mod_eq_zero,true_and]

private theorem lemma92PrimeSearchRAM_at_end {w z : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z z)
    (hw : 0< w) (lo : 2≤ z) (cap : 2*z<2^w) : lemma92PrimeSearchRAM_Found (run primeSearchCode ω c 3) z := by
  have stop := (lemma92PrimeSearchRAM_branchTests c h hw lo le_rfl cap).1
  simp only [BitVec.ofNat_eq_ofNat,decide_true] at stop
  obtain ⟨pc,unit,val,_⟩:=h
  simp [lemma92PrimeSearchRAM_Found,run,Function.iterate_succ_apply',step,Config.assign,primeSearchCode,pc,unit,val,stop]

private theorem lemma92PrimeSearchRAM_divides {w z d : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z d)
    (hw : 0< w) (lo : 2≤ d) (small : d< z) (cap : 2*z<2^w) (dv : d∣z) :
    lemma92PrimeSearchRAM_Candidate (run primeSearchCode ω c 8) (z+1) := by
  obtain ⟨stop,div⟩:=lemma92PrimeSearchRAM_branchTests c h hw lo small.le cap
  simp only [BitVec.ofNat_eq_ofNat,decide_eq_false (Nat.ne_of_gt small)] at stop
  simp only [BitVec.ofNat_eq_ofNat] at div
  obtain ⟨pc,unit,val,_⟩:=h
  simp [lemma92PrimeSearchRAM_Candidate,run,Function.iterate_succ_apply',step,Config.assign,primeSearchCode,pc,unit,val,stop,BitVec.umod_eq,div,
    Nat.ne_of_gt small,dv,BitVec.toNat_add,BitVec.toNat_one hw,Nat.mod_eq_of_lt (by omega : z+1<2^w)]

private theorem lemma92PrimeSearchRAM_passes {w z d : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z d)
    (hw : 0< w) (lo : 2≤ d) (small : d< z) (cap : 2*z<2^w) (dv : ¬d∣z) :
    lemma92PrimeSearchRAM_Trial (run primeSearchCode ω c 8) z (d+1) := by
  obtain ⟨stop,div⟩:=lemma92PrimeSearchRAM_branchTests c h hw lo small.le cap
  simp only [BitVec.ofNat_eq_ofNat,decide_eq_false (Nat.ne_of_gt small)] at stop
  simp only [BitVec.ofNat_eq_ofNat] at div
  obtain ⟨pc,unit,val,divisor⟩:=h
  simp [lemma92PrimeSearchRAM_Trial,run,Function.iterate_succ_apply',step,Config.assign,primeSearchCode,pc,unit,val,divisor,stop,
    BitVec.umod_eq,div,Nat.ne_of_gt small,dv,BitVec.toNat_add,BitVec.toNat_one hw,Nat.mod_eq_of_lt (by omega : d+1<2^w)]

private theorem lemma92PrimeSearchRAM_scan {w z d : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z d)
    (hw : 0< w) (lo : 2≤ d) (le : d≤ z) (cap : 2*z<2^w) (before : ∀ j,2≤ j → j< d → ¬j∣z) :
    ∃ e, Reach primeSearchCode ω c e ∧
       ((z.Prime ∧ lemma92PrimeSearchRAM_Found e z) ∨ (¬z.Prime ∧ lemma92PrimeSearchRAM_Candidate e (z+1))) := by
  by_cases eq : d=z
  · subst d
    exact ⟨_,⟨3,rfl⟩,Or.inl ⟨Nat.prime_def_lt'.mpr ⟨lo,before⟩,lemma92PrimeSearchRAM_at_end ω c h hw lo cap⟩⟩
  by_cases dv : d∣z
  · exact ⟨_,⟨8,rfl⟩,Or.inr ⟨fun prime => (Nat.prime_def_lt'.mp prime).2 d lo (by omega) dv,
      lemma92PrimeSearchRAM_divides ω c h hw lo (by omega) cap dv⟩⟩
  · have step:=lemma92PrimeSearchRAM_passes ω c h hw lo (by omega) cap dv
    have next (j : ℕ) (hj : 2≤ j) (hlt : j< d+1) : ¬j∣z := by
      by_cases e : j=d
      · simpa [e] using dv
      · exact before _ hj (by omega)
    obtain ⟨e,reach,result⟩:=lemma92PrimeSearchRAM_scan ω _ step hw (by omega) (by omega) cap next
    exact ⟨e,(show Reach primeSearchCode ω c _ from ⟨8,rfl⟩).trans reach,result⟩
termination_by z-d
decreasing_by omega

private theorem lemma92PrimeSearchRAM_search {w z p : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Candidate c z)
    (hw : 0< w) (lo : 2≤ z) (le : z≤ p) (cap : 2*p<2^w)
    (prime : p.Prime) (minimal : ∀ j,z≤ j → j< p → ¬j.Prime) :
    ∃ e, Reach primeSearchCode ω c e ∧ lemma92PrimeSearchRAM_Found e p := by
  have init:=lemma92PrimeSearchRAM_beginTrial ω c h hw (by omega)
  obtain ⟨e,toE,status⟩:=lemma92PrimeSearchRAM_scan ω _ init hw le_rfl lo (by omega) (by intro j hj hlt; omega)
  have reach := (show Reach primeSearchCode ω c _ from ⟨1,rfl⟩).trans toE
  rcases status with ⟨hz,found⟩|⟨composite,next⟩
  · have eq : z=p := by by_contra! ne; exact minimal z le_rfl (by omega) hz
    exact ⟨e,reach,eq ▸ found⟩
  · have lt : z< p := by
      by_contra! no
      have ez : z=p := by omega
      exact composite (ez ▸ prime)
    obtain ⟨f,toF,done⟩:=lemma92PrimeSearchRAM_search ω e next hw (by omega) (by omega) cap prime (fun j hj => minimal _ (by omega))
    exact ⟨f,reach.trans toF,done⟩
termination_by p-z
decreasing_by omega

theorem least_prime {w x p : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=0)
    (reg : (c.mem 1).toNat=x) (lo : 1≤ x) (lt : x< p) (prime : p.Prime)
    (minimal : ∀ j,x< j → j< p → ¬j.Prime) (cap : 2*p<2^w) :
    ∃ e, Reach primeSearchCode ω c e ∧ e.pc=13 ∧ (e.mem 3).toNat=p := by
  have hw : 0< w := by
    by_contra! hz
    rw [show w=0 by omega,pow_zero] at cap
    omega
  have h:=lemma92PrimeSearchRAM_start ω c pc reg hw (by omega)
  obtain ⟨e,reach,done⟩:=lemma92PrimeSearchRAM_search ω _ h hw (by omega) lt cap prime (fun j hj => minimal _ (by omega))
  exact ⟨e,(show Reach primeSearchCode ω c _ from ⟨2,rfl⟩).trans reach,done⟩

theorem footprint {w : ℕ} (ω : Tape w) (c : Config w) (t : ℕ) :
    (run primeSearchCode ω c t).written ⊆ c.written∪{2,3,4,5} := by
  apply run_within
  · intro I hI
    simp only [primeSearchCode,List.mem_cons,List.not_mem_nil,or_false] at hI
    rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]
  · exact Finset.subset_union_left

theorem preserves_io {w : ℕ} (ω : Tape w) (c : Config w) (t : ℕ) :
    let d:=run primeSearchCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have one (z : Config w) : let d:=step primeSearchCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos := by
    cases e : primeSearchCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem := List.mem_of_getElem? e
      simp only [primeSearchCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign] <;> split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    have ⟨a,b,d⟩:=one (run primeSearchCode ω c t)
    rw [run_succ]; exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2⟩

theorem preserves_register {w : ℕ} (ω : Tape w) (c : Config w) (t a : ℕ)
    (outside : a∉({2,3,4,5} : Finset ℕ)) : (run primeSearchCode ω c t).mem a=c.mem a := by
  have h2 : a≠2 := by rintro rfl; simp at outside
  have h3 : a≠3 := by rintro rfl; simp at outside
  have h4 : a≠4 := by rintro rfl; simp at outside
  have h5 : a≠5 := by rintro rfl; simp at outside
  have one (z : Config w) : (step primeSearchCode ω z).mem a=z.mem a := by
    cases e : primeSearchCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem:=List.mem_of_getElem? e
      simp only [primeSearchCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign,Function.update_of_ne,h2,h3,h4,h5] <;> split <;> rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,one,ih]

theorem firstPrimeAbove_min {x j : ℕ} (hx : x≠0) (lo : x< j) (hi : j< firstPrimeAbove x) : ¬j.Prime := by
  unfold firstPrimeAbove at hi
  cases eqn : (List.range (2*x+1)).find? (fun a => decide (x< a ∧ a.Prime)) with
  | some p =>
    rw [eqn] at hi
    have m := (List.find?_range_eq_some.mp eqn).2.2 j hi
    simpa [lo] using m
  | none =>
    obtain ⟨p,hp,hxp,upper⟩:=Nat.exists_prime_lt_and_le_two_mul x hx
    have no:=List.find?_eq_none.mp eqn p (List.mem_range.mpr (by omega))
    simp [hxp,hp] at no

theorem signed_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let w:=(64*(k+2)+3)*ell n
    2*hashPrime (hashB σ m)<2^w ∧ 2*(residualPrime n m σ : ℕ)<2^w := by
  obtain ⟨small,large⟩:=seed_moduli_fit k n m σ hmn hn hσ
  have positive:=MainProof.ell_pos n
  have exponent : (64*(k+2)+2)*ell n+1≤(64*(k+2)+3)*ell n := by nlinarith
  have grow : 2^((64*(k+2)+2)*ell n+1) ≤ 2^((64*(k+2)+3)*ell n) :=
    Nat.pow_le_pow_right (by decide) exponent
  rw [pow_succ'] at grow
  exact ⟨(Nat.mul_lt_mul_of_pos_left small (by decide : 0<2)).trans_le grow,
    (Nat.mul_lt_mul_of_pos_left large (by decide : 0<2)).trans_le grow⟩

end PrimeSearch
end ExactPatternStream.ImplementationProof
end

/- Stage.PrimeSearchInline -/
section
namespace ExactPatternStream.ImplementationProof.PrimeSearch
open DynBrooks MachineProof

theorem inline_least_prime {P : Program} {b w x p : ℕ}
    (code : AtBoundary P primeSearchCode b 13) (ω : Tape w) (c : Config w) (pc : c.pc=b)
    (reg : (c.mem 1).toNat=x) (lo : 1≤ x) (lt : x< p) (prime : p.Prime)
    (minimal : ∀ j,x< j → j< p → ¬j.Prime) (cap : 2*p<2^w) :
    ∃ t, (run P ω c t).pc=b+13 ∧ ((run P ω c t).mem 3).toNat=p ∧
      ∀ j≤ t, let d:=run P ω c j
             d.written⊆c.written∪{2,3,4,5} ∧ d.input=c.input ∧ d.output=c.output ∧
               d.coinPos=c.coinPos ∧ ∀ a∉({2,3,4,5} : Finset ℕ),d.mem a=c.mem a := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  obtain ⟨d,hd,hpc,hreg⟩:=least_prime ω c₀ rfl reg lo lt prime minimal cap
  obtain ⟨t,finish,trace⟩:=inline_to_halt code (by decide) (by decide) ω c₀ d hd hpc
  rw [lift] at finish trace
  refine ⟨t,?_,?_,?_⟩
  · rw [finish]; exact congrArg (b+·) hpc
  · rw [finish]; exact hreg
  · intro j hj; rw [trace j hj]
    obtain ⟨inn,out,coin⟩:=preserves_io ω c₀ j
    exact ⟨footprint ω c₀ j,inn,out,coin,preserves_register ω c₀ j⟩

end ExactPatternStream.ImplementationProof.PrimeSearch
end

/- Stage.ResidualPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92ResidualPrimeBoot_power_value {w : ℕ} (mem : ℕ → BitVec w) (m σ : ℕ)
    (reg : mem 2=BitVec.ofNat w (2^Nat.clog 2 (m+σ))) :
    regEval residualPowerOps mem 1=BitVec.ofNat w (2^(4*bigL σ m)) := by
  simp only [residualPowerOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,
    Function.update_self,RegOp.eval,reg,BitVec.ofNat_mul_ofNat,←pow_add]
  unfold bigL
  congr 2 <;> ring

theorem residual_prime_boot_append (pre post : Program) :
    ResidualPrimeBootAt (pre ++ residualPrimeBootCode pre.length ++ post) pre.length := by
  have fetch := inline_append pre (residualPrimeBootCode pre.length) post
  refine ⟨fetch 0 (by change 0 < 31; decide),?_,?_,?_,?_⟩
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 1+j < 31; omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 5 at hj
    rw [Nat.add_assoc,fetch _ (by change 10+j < 31; omega)]
    interval_cases j <;> rfl
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 15+j < 31; omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 3 at hj
    rw [Nat.add_assoc,fetch _ (by change 28+j < 31; omega)]
    interval_cases j <;> rfl

theorem residual_prime_boot {Q : Program} {w entry : ℕ} (code : ResidualPrimeBootAt Q entry)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry) (m σ n : ℕ)
    (len : (c.mem 172).toNat=m) (alphabet : (c.mem 171).toNat=σ)
    (pos : 0 < m+σ) (fit : 4*(m+σ) < 2^w) (primeFit : 2*(residualPrime n m σ : ℕ) < 2^w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+31 ∧ (d.mem 17).toNat=(residualPrime n m σ : ℕ) ∧
      d.mem 1=d.mem 17 ∧ d.mem 2=1 ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ (∀ i, 17 < i → d.mem i=c.mem i) ∧
      d.written ⊆ c.written∪(Finset.range 6∪{17}) := by
  let a := c.assign 0 (c.mem 172+c.mem 171)
  have single : step Q ω c=a := by rw [step,pc,code.add]
  have sum : (a.mem 0).toNat=m+σ := by
    simp [a,Config.assign,BitVec.toNat_add,len,alphabet,Nat.mod_eq_of_lt (by omega : m+σ < 2^w)]
  obtain ⟨b,ab,pcB,cover,_,inB,outB,coinB,wrB,keepB⟩ :=
    inline_clog code.logarithm ω a (by simp [a,Config.assign,pc]) sum pos fit
  let x := run Q ω b 5
  have pcode : ∀ i < residualPowerOps.length,Q[b.pc+i]?=residualPowerOps[i]?.map Assignment.instr :=
    pcB.symm ▸ code.power
  obtain ⟨pcX,memX,inX,outX,coinX,wrX⟩ := reg_circuit Q ω residualPowerOps b pcode
  have xloc : x.pc=entry+15 := by change x.pc=b.pc+5 at pcX; rw [pcX,pcB]
  let limit := 2^(4*bigL σ m)
  let p : ℕ := residualPrime n m σ
  have eqPrime : p=firstPrimeAbove limit := rfl
  have nonzero : limit ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  obtain ⟨isPrime,greater,_⟩ := firstPrimeAbove_spec nonzero
  have limFit : limit < 2^w := by change 2*firstPrimeAbove limit < 2^w at primeFit; omega
  have xval : (x.mem 1).toNat=limit := by
    change x.mem=regEval residualPowerOps b.mem at memX
    rw [memX,lemma92ResidualPrimeBoot_power_value _ _ _ cover,BitVec.toNat_ofNat,Nat.mod_eq_of_lt limFit]
  obtain ⟨t,pcY,pVal,frameY⟩ := PrimeSearch.inline_least_prime code.prime ω x xloc xval
    (Nat.pos_of_ne_zero nonzero) greater isPrime (fun _ => PrimeSearch.firstPrimeAbove_min nonzero) primeFit
  let y := run Q ω x t
  obtain ⟨wrY,inY,outY,coinY,keepY⟩ := frameY t le_rfl
  let d := run Q ω y 3
  have dcode : ∀ i < residualSamplerArgs.length,Q[y.pc+i]?=residualSamplerArgs[i]?.map Assignment.instr :=
    (show y.pc=entry+28 from pcY).symm ▸ code.install
  obtain ⟨pcD,memD,inD,outD,coinD,wrD⟩ := reg_circuit Q ω residualSamplerArgs y dcode
  change d.pc=y.pc+3 at pcD
  change d.mem=regEval residualSamplerArgs y.mem at memD
  have saved : d.mem 17=y.mem 3 := by rw [memD]; simp [regEval,residualSamplerArgs,Assignment.apply,RegOp.eval]
  refine ⟨d,(Reach.one single).trans (ab.trans (((show Reach Q ω b x from ⟨5,rfl⟩).trans
    (show Reach Q ω x y from ⟨t,rfl⟩)).trans ⟨3,rfl⟩)),pcD.trans (congrArg (·+3) pcY),
    by rw [saved]; exact pVal,?_,?_,inD.trans (inY.trans (inX.trans inB)),outD.trans (outY.trans (outX.trans outB)),
    coinD.trans (coinY.trans (coinX.trans coinB)),?_,?_⟩
  · rw [saved,memD]; simp [regEval,residualSamplerArgs,Assignment.apply,RegOp.eval]
  · rw [memD]; rfl
  · intro i hi
    have frameD : d.mem i=y.mem i := by
      rw [memD]; simp [regEval,residualSamplerArgs,Assignment.apply,Function.update_of_ne,
        show i ≠ 17 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
    have frameX : x.mem i=b.mem i := by
      change x.mem=regEval residualPowerOps b.mem at memX
      rw [memX]; simp [regEval,residualPowerOps,Assignment.apply,Function.update_of_ne,show i ≠ 1 by omega]
    exact frameD.trans ((keepY i (by simp; omega)).trans (frameX.trans ((keepB i (by omega)).trans
      (Function.update_of_ne (by omega : i ≠ 0) _ _))))
  · let arena := c.written∪(Finset.range 6∪{17})
    have r6 : Finset.range 6 ⊆ arena := Finset.subset_union_left.trans Finset.subset_union_right
    have aCap : a.written ⊆ arena := Finset.insert_subset_iff.mpr
      ⟨r6 (by decide),Finset.subset_union_left⟩
    have bCap := wrB.trans (Finset.union_subset aCap ((Finset.range_mono (by decide : 5 ≤ 6)).trans r6))
    have xCap : x.written ⊆ arena := by
      change x.written=b.written∪regCells residualPowerOps at wrX
      rw [wrX]; exact Finset.union_subset bCap ((by decide : regCells residualPowerOps ⊆ Finset.range 6).trans r6)
    have yCap := wrY.trans (Finset.union_subset xCap ((by decide : ({2,3,4,5} : Finset ℕ) ⊆ Finset.range 6).trans r6))
    change d.written=y.written∪regCells residualSamplerArgs at wrD
    rw [wrD]; exact Finset.union_subset yCap
      ((by decide : regCells residualSamplerArgs ⊆ Finset.range 6∪{17}).trans Finset.subset_union_right)

theorem residual_boot_operands (m σ n : ℕ) :
    4*(m+σ) ≤ 2*(residualPrime n m σ : ℕ) := by
  let p : ℕ := residualPrime n m σ
  change 4*(m+σ) ≤ 2*p
  by_cases small : m+σ ≤ 1
  · have pmin : 2 ≤ p := (residualPrime n m σ).property.two_le
    omega
  · let e := Nat.clog 2 (m+σ)
    have ep : 0 < e := Nat.clog_pos (by decide) (by omega)
    have xle : m+σ ≤ 2^e := Nat.le_pow_clog (by decide) _
    have expo : e+1 ≤ 4*bigL σ m := by change e+1 ≤ 4*(8*e); omega
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) expo
    rw [pow_succ] at bound
    have gt : 2^(4*bigL σ m) < p := (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.1
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedRowWidth -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open MainProof HashProof

theorem width_from_headers {k n m σ : ℕ} (hm : 1≤ m) (hmn : m≤ n) (hn : 3≤ n)
    (hσ : 1≤ σ) (bound : σ≤ n^k) :
    let w:=(8*(64*(k+2)+2))*ell n
    let q:=hashQ (hashB σ m)
    2*blockLen σ m<2^w ∧ 0< q ∧ 2*q< w ∧ hashPrime (hashB σ m)≤2^q ∧ (hashPrime (hashB σ m))^2<2^w := by
  let d:=(64*(k+2)+2)*ell n
  let w:=8*d
  have width_eq : (8*(64*(k+2)+2))*ell n=w := by simp [w,d,Nat.mul_assoc]
  dsimp only
  rw [width_eq]
  have cover : 2^(4*bigL σ m)<2^d :=
    (residualPrime_bounds k n m σ hmn hn bound).1.trans (seed_moduli_fit k n m σ hmn hn bound).2
  have ll : 4*bigL σ m< d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cover
  have logle : Nat.clog 2 (bigL σ m)≤ bigL σ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨_,r,hs⟩:=packed_widths hσ hm
  have raw : levelBits σ m 0< w := by dsimp [w]; omega
  have node : levelBits σ m 1< w := by
    have hn:=hs 1 (by decide)
    unfold hashB at hn
    dsimp [w]; omega
  have header : m+3 ≤ 2^(ell n+1) := by rw [pow_succ]; have:=lt_pow_ell n; omega
  have bp : Nat.clog 2 (bigL σ m)>0 := by
    have a : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    apply Nat.clog_pos (by decide)
    unfold bigL; omega
  have b4 : 4≤ hashB σ m := by unfold hashB; omega
  have qpos : 0< hashQ (hashB σ m) := by unfold hashQ; omega
  have lo : ell n≤ d := by
    have := Nat.le_mul_of_pos_left (ell n) (show 0<64*(k+2)+2 by omega)
    exact this
  have dpos : 2≤ d := by
    have :=Nat.mul_le_mul_left (64*(k+2)+2) (ell_pos n)
    dsimp [d]; omega
  have cnt : Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2 ≤ 2*w := by
    simp [levelBits] at raw node
    omega
  have width_bits : 2*w≤2^(d+4) := by
    have cover : d≤2^d := Nat.lt_two_pow_self.le
    dsimp [w]; rw [pow_add]; norm_num; omega
  have block : 2*blockLen σ m<2^w := calc
    _ ≤ 2 * (2^(ell n+1) * 2^(d+4)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul header (cnt.trans width_bits))
    _ = 2^(1+(ell n+1)+(d+4)) := by simp only [pow_add,pow_one,Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega)
  have hb : 2+hashB σ m+bCnt σ m< w := by simpa [levelBits] using node
  have both : 2*hashQ (hashB σ m)< w := by unfold hashQ; omega
  have pcap:=(prime_interval _ b4).2
  refine ⟨block,qpos,both,pcap,?_⟩
  calc
    _ ≤ (2^(hashQ (hashB σ m)))^2 := Nat.pow_le_pow_left pcap _
    _ = 2^(2*hashQ (hashB σ m)) := by rw [←pow_mul,Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) both

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_bounds {k n m σ w : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 3 ≤ n)
    (hs : 1 ≤ σ) (bound : σ ≤ n^k) (wide : (8*(64*(k+2)+2))*ell n ≤ w) :
    let ph := hashPrime (hashB σ m)
    let pr : ℕ := residualPrime n m σ
    let L := bigL σ m
    let q := hashQ (hashB σ m)
    let g := w/(2*q)
    n < 2^w ∧ 2*pr < 2^w ∧ 2*ph < 2^w ∧ 4*(m+σ) < 2^w ∧
      4*(L+1) < 2^w ∧ 4*(σ+2) < 2^w ∧ 0 < w ∧ 2*blockLen σ m < 2^w ∧
      0 < q ∧ 2*q < w ∧ 0 < g ∧ 2*g < 2^w ∧ ph*ph < 2^w ∧ (ph*ph)^g ≤ 2^w := by
  intro ph pr L q g
  let W := (8*(64*(k+2)+2))*ell n
  have pow : 2^W ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
  have minExp : (64*(k+2)+3)*ell n ≤ w := (Nat.mul_le_mul_right (ell n)
    (show 64*(k+2)+3 ≤ 8*(64*(k+2)+2) by omega)).trans wide
  have powS := Nat.pow_le_pow_right (by decide : 0 < 2) minExp
  obtain ⟨hph,hpr⟩ := PrimeSearch.signed_fits k n m σ hmn hn bound
  have rCap : 2*pr < 2^w := hpr.trans_le powS
  have pCap : 2*ph < 2^w := hph.trans_le powS
  obtain ⟨block,qpos,qFit,field,square⟩ := width_from_headers hm hmn hn hs bound
  have qword : 2*q < w := qFit.trans_le wide
  let a := Nat.clog 2 (m+σ)
  have ap : 0 < a := Nat.clog_pos (by decide) (by omega)
  have Lp : 0 < L := by change 0 < 8*a; omega
  have peak : 2^(4*L) < pr := (firstPrimeAbove_spec (x:=2^(4*L)) (by positivity)).2.1
  have cover : m+σ ≤ 2^a := Nat.le_pow_clog (by decide) _
  have two : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ap
  have shift := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+3 ≤ 4*L by change a+3 ≤ 4*(8*a); omega)
  rw [pow_add] at shift
  norm_num at shift
  have sigmaFit : 4*(σ+2) < 2^w := by omega
  have powerL : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have pad := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+2 ≤ 4*L by omega)
  rw [pow_add] at pad
  norm_num at pad
  have logFit : 4*(L+1) < 2^w := by omega
  have ncap : n < 2^w := (MainProof.lt_pow_ell n).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (show 0 < 8*(64*(k+2)+2) by omega)).trans wide))
  have denom : 0 < 2*q := by change 0 < hashQ (hashB σ m) at qpos; dsimp [q]; omega
  have gp : 0 < g := Nat.div_pos qword.le denom
  have packed : (2*q)*g ≤ w := Nat.mul_div_le _ _
  have twice : 2*g ≤ w := (Nat.mul_le_mul_right g (by omega : 2 ≤ 2*q)).trans packed
  have squareFit : ph*ph < 2^w := by simpa [ph,pow_two] using square.trans_le pow
  have capacity : (ph*ph)^g ≤ 2^w := calc
    (ph*ph)^g ≤ (((2:ℕ)^q)*2^q)^g := Nat.pow_le_pow_left (Nat.mul_le_mul field field) _
    _ = 2^((2*q)*g) := by rw [←pow_add,←pow_mul]; congr 2; omega
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) packed
  refine ⟨ncap,rCap,pCap,(residual_boot_operands m σ n).trans_lt rCap,logFit,sigmaFit,by omega,
    block.trans_le pow,qpos,qword,gp,twice.trans_lt Nat.lt_two_pow_self,squareFit,capacity⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.TrainingLeafRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem training_leaf_frame {w : ℕ} (Q : Program) (coins : ℕ → BitVec w) (c : Config w)
    (placed : ∀ j < trainingLeafOps.length, Q[c.pc+j]? = trainingLeafOps[j]?.map Assignment.instr)
    (j : ℕ) (notLength : j ≠ 4) (notValue : j ≠ 5) :
    (run Q coins c trainingLeafOps.length).mem j = c.mem j := by
  obtain ⟨_, mem, _, _, _, _⟩ := reg_circuit Q coins trainingLeafOps c placed
  rw [mem]
  simp [trainingLeafOps, regEval, Assignment.apply, Function.update_of_ne notLength,
    Function.update_of_ne notValue]

end ExactPatternStream.MachineProof
end

/- Stage.FirstPatternPacket -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

theorem first_pattern_packet {w σ m p : ℕ} [NeZero p] (pre post Q : Program)
    (image : pre++firstPatternPacketCode++post=Q) (ω : Tape w) (f : Config w) (a : ZMod p) (x : Fin σ)
    (pos : f.pc=pre.length) (unit : f.mem 8=1) (label : (f.mem 0).toNat=x.val)
    (word : (f.mem 18).toNat=x.val+1) (digit : x.val+1< p)
    (prime : (f.mem 17).toNat=p) (head : f.mem 6=BitVec.ofNat w σ)
    (mode : f.mem 3=0) (length : f.mem 4=0) (value : f.mem 5=0) (positive : 1<2^w) :
    let mid := run Q ω f 4
    let d := run Q ω f 20
    let enc := packedLabelWord w σ m 0
    (mid.mem 4).toNat=1 ∧ (mid.mem 5).toNat=x.val+1 ∧
      d.pc=pre.length+20 ∧ d.input=f.input ∧ d.output=f.output ∧ d.coinPos=f.coinPos ∧
      trainingProbeRep enc d (.counting .guard (.raw x.val) 1) ∧
      d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=0 ∧
      (∀ i∉regCells trainingDoneOps,d.mem i=f.mem i) ∧ d.written=f.written∪regCells trainingDoneOps := by
  intro mid d enc
  have leafAt (j : ℕ) (hj : j< trainingLeafOps.length) :
      Q[f.pc+j]?=trainingLeafOps[j]?.map Assignment.instr := by
    have read := inline_append pre trainingLeafCode (trainingDoneCode++post) j (by simpa [trainingLeafCode] using hj)
    rw [←image]
    simpa only [firstPatternPacketCode,pos,trainingLeafCode,List.append_assoc,List.getElem?_map] using read
  obtain ⟨pcM,memM,inM,outM,coinM,wrM⟩ := reg_circuit Q ω trainingLeafOps f leafAt
  change mid.mem=regEval trainingLeafOps f.mem at memM
  have loc : mid.pc=pre.length+4 := pcM.trans (congrArg (·+4) pos)
  have scale : (mid.mem 4).toNat=1 := by
    rw [memM]
    change (f.mem 4+f.mem 8).toNat=1
    rw [BitVec.toNat_add,length,unit]
    change (0%2^w + 1%2^w)%2^w=1
    rw [Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt positive,Nat.mod_eq_of_lt positive]
  have val : (mid.mem 5).toNat=x.val+1 := by
    rw [memM]
    change ((f.mem 5*f.mem 16+f.mem 18)%f.mem 17).toNat=_
    rw [BitVec.toNat_umod,BitVec.toNat_add,BitVec.toNat_mul,value,word,prime]
    change (((0%2^w)*(f.mem 16).toNat%2^w + (x.val+1))%2^w)%p=x.val+1
    have fit : x.val+1<2^w := word ▸ (f.mem 18).isLt
    rw [Nat.zero_mod,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt digit]
  have leafKeep (i : ℕ) (h4 : i≠4) (h5 : i≠5) : mid.mem i=f.mem i :=
    training_leaf_frame Q ω f leafAt i h4 h5
  have doneAt (j : ℕ) (hj : j< trainingDoneOps.length) :
      Q[mid.pc+j]?=trainingDoneOps[j]?.map Assignment.instr := by
    have source := inline_append (pre++trainingLeafCode) trainingDoneCode post j (by simpa [trainingDoneCode] using hj)
    have four : trainingLeafCode.length=4 := rfl
    rw [←image]
    simpa only [firstPatternPacketCode,loc,List.length_append,four,List.append_assoc,
      trainingDoneCode,List.getElem?_map] using source
  have packed : mid.mem 0=enc (.raw x.val) := by
    change mid.mem 0=packedLabelWord w σ m 0 (.raw x.val)
    rw [leafKeep 0 (by decide) (by decide),packed_raw_label w σ m x.val x.isLt,←label]
    simp
  have init : trainingProbeRep enc mid (.symbol .guard) :=
    ⟨(leafKeep 6 (by decide) (by decide)).trans (head.trans (packed_guard_label w σ m).symm),
     (leafKeep 3 (by decide) (by decide)).trans mode⟩
  let q : ProbeAcc p := (.symbol .guard,(1,fpEnc p (.sym x.val)),false)
  obtain ⟨pcD,inD,outD,coinD,wrD,frame,model,clear4,clear5,unlocked⟩ :=
    training_probe_transition Q ω mid a q enc (.raw x.val) doneAt packed
      ((leafKeep 8 (by decide) (by decide)).trans unit) rfl init trivial
  have endAt : d=run Q ω mid trainingDoneOps.length := run_add Q ω f 4 16
  rw [endAt]
  refine ⟨scale,val,pcD.trans (by rw [loc]; rfl),inD.trans inM,outD.trans outM,coinD.trans coinM,
    model,clear4,?_,unlocked,?_,?_⟩
  · simpa [trainSink,q] using clear5
  · intro i outside
    have h4 : i≠4 := fun h => outside (h ▸ (by rw [training_done_charge]; decide))
    have h5 : i≠5 := fun h => outside (h ▸ (by rw [training_done_charge]; decide))
    exact (frame i outside).trans (leafKeep i h4 h5)
  · change mid.written=f.written∪regCells trainingLeafOps at wrM
    have sub : regCells trainingLeafOps⊆regCells trainingDoneOps := by rw [training_done_charge]; decide
    rw [wrD,wrM,Finset.union_assoc,Finset.union_eq_right.mpr sub]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingInputRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_input_read {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    (code : ∀ i < trainingInputCode.length,Q[c.pc+i]?=trainingInputCode[i]?)
    (symbol : ℕ) (tail : List ℕ) (input : c.input=(symbol+1)::tail)
    (unit : c.mem 8=1) (fit : symbol+1 < 2^w) :
    let d := run Q ω c trainingInputCode.length
    d.pc=c.pc+2 ∧ d.input=tail ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 0=BitVec.ofNat w symbol ∧ (d.mem 18).toNat=symbol+1 ∧
    d.written=insert 0 (insert 18 c.written) ∧
    (∀ j, j ≠ 0 → j ≠ 18 → d.mem j=c.mem j) := by
  have atRead : Q[c.pc]?=some (.read 18) := by simpa [trainingInputCode] using code 0 (by decide)
  have atSub : Q[c.pc+1]?=some (.sub 0 18 8) := code 1 (by decide)
  let a := {c.assign 18 (BitVec.ofNat w (symbol+1)) with input := tail}
  let b := a.assign 0 (BitVec.ofNat w symbol)
  have first : step Q ω c=a := by simp [step,atRead,input,a]
  have sub : BitVec.ofNat w (symbol+1) - BitVec.ofNat w 1 = BitVec.ofNat w symbol := by
    simpa only [Nat.add_sub_cancel] using
      BitVec.ofNat_sub_ofNat_of_le (w:=w) (symbol+1) 1 (by omega) (by omega)
  have apc : a.pc=c.pc+1 := rfl
  have second : step Q ω a=b := by
    rw [step,apc,atSub]
    change a.assign 0 _ = b
    have digit : a.mem 18=BitVec.ofNat w (symbol+1) := by simp [a,Config.assign]
    have one : a.mem 8=BitVec.ofNat w 1 := by simpa [a,Config.assign] using unit
    rw [digit,one,sub]
  have run2 : run Q ω c trainingInputCode.length=b := by
    change run Q ω c (1+1)=_
    rw [run_succ,run_succ,run_zero,first,second]
  rw [run2]
  refine ⟨by simp [a,b,Config.assign,Nat.add_assoc],rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · simp [a,b,Config.assign]
  · simp [a,b,Config.assign,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · intro j h0 h18
    simp [a,b,Config.assign,Function.update_of_ne h0,Function.update_of_ne h18]

end ExactPatternStream.MachineProof
end

/- Stage.PatternCountingRead -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

theorem counting_pattern_read {w σ m p : ℕ} [NeZero p] (pre post : Program)
    (ω : Tape w) (f : Config w) (a : ZMod p) (x y : Fin σ) (n : ℕ)
    (pc : f.pc=pre.length) (input : f.input=[x.val+1]) (unit : f.mem 8=1)
    (symbolFit : σ ≤ 2^w) (digitFit : x.val+1 < 2^w) (digit : x.val+1 < p)
    (prime : (f.mem 17).toNat=p) (zeroLen : f.mem 4=0) (zeroVal : f.mem 5=0) :
    let Q := pre++trainingInputCode++firstPatternPacketCode++post
    let enc := packedLabelWord w σ m 0
    let next := probeRead (.counting .guard (.raw y.val) n) (.raw x.val)
    let mid := run Q ω f 6
    let d := run Q ω f 22
    trainingProbeRep enc f (.counting .guard (.raw y.val) n) →
      (mid.mem 4).toNat=1 ∧ (mid.mem 5).toNat=x.val+1 ∧
      d.pc=pre.length+22 ∧ d.input=[] ∧ d.output=f.output ∧ d.coinPos=f.coinPos ∧
      trainingProbeRep enc d next ∧ d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=bitWord w next.locked ∧
      (∀ z, z≠0 → z≠18 → z∉regCells trainingDoneOps → d.mem z=f.mem z) ∧
      d.written=insert 0 (insert 18 f.written) ∪ regCells trainingDoneOps := by
  intro Q enc next mid d rep
  let c := run Q ω f 2
  have readAt (j : ℕ) (hj : j< trainingInputCode.length) : Q[f.pc+j]?=trainingInputCode[j]? := by
    simpa only [Q,pc,List.append_assoc] using inline_append pre trainingInputCode (firstPatternPacketCode++post) j hj
  obtain ⟨pcC,ins,outs,curC,label,word,wC,keepC⟩ := training_input_read Q ω f readAt x.val [] input unit digitFit
  change ∀ i, i≠0 → i≠18 → c.mem i=f.mem i at keepC
  have leafAt (j : ℕ) (hj : j< trainingLeafOps.length) : Q[c.pc+j]?=trainingLeafOps[j]?.map Assignment.instr := by
    simpa only [Q,firstPatternPacketCode,show c.pc=pre.length+2 from pcC.trans (congrArg (·+2) pc),
      List.length_append,show trainingInputCode.length=2 from rfl,trainingLeafCode,List.getElem?_map,List.append_assoc] using
      inline_append (pre++trainingInputCode) trainingLeafCode (trainingDoneCode++post) j (by simpa [trainingLeafCode] using hj)
  let u := run Q ω c 4
  obtain ⟨pcU,memU,inU,outU,coinU,wU⟩ := reg_circuit Q ω trainingLeafOps c leafAt
  change u.mem=regEval trainingLeafOps c.mem at memU
  have loc : u.pc=(pre++trainingInputCode++trainingLeafCode).length := by
    change u.pc=c.pc+4 at pcU
    rw [pcU,show c.pc=pre.length+2 from pcC.trans (congrArg (·+2) pc)]
    simp [List.length_append,trainingInputCode,trainingLeafCode,trainingLeafOps]
  have positive : 1 < 2^w := by omega
  have len : (u.mem 4).toNat=1 := by
    rw [memU]
    change (c.mem 4+c.mem 8).toNat=1
    rw [BitVec.toNat_add,keepC 4 (by decide) (by decide),zeroLen,keepC 8 (by decide) (by decide),unit]
    change (0%2^w+1%2^w)%2^w=1
    rw [Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt positive,Nat.mod_eq_of_lt positive]
  have val : (u.mem 5).toNat=x.val+1 := by
    rw [memU]
    change ((c.mem 5*c.mem 16+c.mem 18)%c.mem 17).toNat=_
    rw [BitVec.toNat_umod,BitVec.toNat_add,BitVec.toNat_mul,keepC 5 (by decide) (by decide),zeroVal,
      show (c.mem 18).toNat=x.val+1 from word,keepC 17 (by decide) (by decide),prime]
    change (((0%2^w)*(c.mem 16).toNat%2^w + (x.val+1))%2^w)%p=x.val+1
    rw [Nat.zero_mod,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt digitFit,Nat.mod_eq_of_lt digit]
  have leafKeep (i : ℕ) (h4 : i≠4) (h5 : i≠5) : u.mem i=c.mem i :=
    training_leaf_frame Q ω c leafAt i h4 h5
  have keep (j : ℕ) (j0 : j≠0) (j18 : j≠18) (j4 : j≠4) (j5 : j≠5) : u.mem j=f.mem j :=
    (leafKeep j j4 j5).trans (keepC j j0 j18)
  have before : trainingProbeRep enc u (.counting .guard (.raw y.val) n) :=
    ⟨(keep 6 (by decide) (by decide) (by decide) (by decide)).trans rep.1,
      (keep 3 (by decide) (by decide) (by decide) (by decide)).trans rep.2.1,
      (keep 1 (by decide) (by decide) (by decide) (by decide)).trans rep.2.2.1,
      (keep 2 (by decide) (by decide) (by decide) (by decide)).trans rep.2.2.2⟩
  have raw (z : Fin σ) : enc (.raw z.val)=BitVec.ofNat w z.val := packed_raw_label w σ m _ z.isLt
  have equal : enc (.raw x.val)=enc (.raw y.val) ↔ Label.raw x.val=.raw y.val := by
    rw [raw,raw]
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (x.isLt.trans_le symbolFit),
        Nat.mod_eq_of_lt (y.isLt.trans_le symbolFit)] at h'
      exact congrArg Label.raw h'
    · intro h; exact congrArg (BitVec.ofNat w) (Label.raw.inj h)
  have completeAt (j : ℕ) (hj : j< trainingDoneOps.length) : Q[u.pc+j]?=trainingDoneOps[j]?.map Assignment.instr := by
    simpa only [Q,firstPatternPacketCode,loc,List.append_assoc,trainingDoneCode,List.getElem?_map] using
      inline_append (pre++trainingInputCode++trainingLeafCode) trainingDoneCode post j (by simpa [trainingDoneCode] using hj)
  let q : ProbeAcc p := (.counting .guard (.raw y.val) n,(1,fpEnc p (.sym x.val)),false)
  obtain ⟨pcD,inD,outD,coinD,wD,frame,model,clear4,clear5,flag⟩ := training_probe_transition
    Q ω u a q enc (.raw x.val) completeAt ((leafKeep 0 (by decide) (by decide)).trans (label.trans (raw x).symm))
    ((keep 8 (by decide) (by decide) (by decide) (by decide)).trans unit) rfl before equal
  have midEq : mid=u := run_add Q ω f 2 4
  have endEq : d=run Q ω u trainingDoneOps.length := (run_add Q ω f 6 16).trans (congrArg (fun st => run Q ω st 16) midEq)
  rw [midEq,endEq]
  refine ⟨len,val,pcD.trans (by rw [loc]; simp only [List.length_append,show trainingInputCode.length=2 from rfl,show trainingLeafCode.length=4 from rfl,show trainingDoneOps.length=16 from rfl]),inD.trans (inU.trans ins),outD.trans (outU.trans outs),
    coinD.trans (coinU.trans curC),model,clear4,?_,flag,?_,?_⟩
  · simpa [trainSink,q] using clear5
  · intro z nz n18 outside
    have h4 : z≠4 := fun h => outside (h ▸ (by rw [training_done_charge]; decide))
    have h5 : z≠5 := fun h => outside (h ▸ (by rw [training_done_charge]; decide))
    exact (frame z outside).trans (keep z nz n18 h4 h5)
  · change u.written=c.written∪regCells trainingLeafOps at wU
    have sub : regCells trainingLeafOps⊆regCells trainingDoneOps := by rw [training_done_charge]; decide
    rw [wD,wU,show c.written=insert 0 (insert 18 f.written) from wC,Finset.union_assoc,Finset.union_eq_right.mpr sub]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingDispatchRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_lock_dispatch {w entry stay promote : ℕ} {Q : Program}
    (code : ∀ j < 3, Q[entry+j]? = (trainingLockCode stay promote)[j]?)
    (coins : ℕ → BitVec w) (c : Config w) (locked : Bool) (wid : 0 < w) (pc : c.pc = entry)
    (flag : c.mem 10 = if locked then 1 else 0) (one : c.mem 8 = 1) :
    let d := run Q coins c (if locked then 3 else 2)
    d.pc = (if locked then promote else stay) ∧ d.input = c.input ∧
      d.output = c.output ∧ d.coinPos = c.coinPos ∧ d.written = insert 24 c.written ∧
      (∀ j ≠ 24, d.mem j = c.mem j) := by
  have at0 : Q[entry]? = some (.sub 24 10 8) := by
    simpa [trainingLockCode] using code 0 (by decide)
  have at1 : Q[entry+1]? = some (.bltz 24 stay) := by
    simpa [trainingLockCode] using code 1 (by decide)
  have at2 : Q[entry+2]? = some (.jmp promote) := by
    simpa [trainingLockCode] using code 2 (by decide)
  have neg : (-1#w).msb = true := by simp [BitVec.neg_one_eq_allOnes, BitVec.msb_allOnes wid]
  cases locked <;>
    simp [run, Function.iterate_succ_apply', step, Config.assign, at0, at1, at2, pc, flag,
      one, neg, Nat.add_assoc]
  all_goals
    intro j h
    exact Function.update_of_ne h _ _

end ExactPatternStream.MachineProof
end

/- Stage.PatternPhaseRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem pattern_phase_dispatch {w base again finish : ℕ} {Q : Program}
    (code : ∀ i < 4, Q[base+i]? = (patternPhaseCode again finish)[i]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc = base)
    (unit : (c.mem 8).toNat = 1) (remaining : ℕ) (count : (c.mem 172).toNat = remaining)
    (positive : 0 < remaining) (cap : 2*remaining < 2^w) :
    let t := if remaining = 1 then 3 else 4
    let d := run Q ω c t
    d.pc = (if remaining = 1 then finish else again) ∧
    (d.mem 172).toNat = remaining-1 ∧ d.input = c.input ∧
    d.output = c.output ∧ d.coinPos = c.coinPos ∧
    (∀ r, r ≠ 172 → r ≠ 173 → d.mem r = c.mem r) ∧
    d.written = insert 173 (insert 172 c.written) := by
  have fetch0 : Q[base]? = some (.sub 172 172 8) := by simpa [patternPhaseCode] using code 0 (by decide)
  have fetch1 : Q[base+1]? = some (.sub 173 172 8) := code 1 (by decide)
  have fetch2 : Q[base+2]? = some (.bltz 173 finish) := code 2 (by decide)
  have fetch3 : Q[base+3]? = some (.jmp again) := code 3 (by decide)
  let x := c.mem 172-c.mem 8
  have xval : x.toNat = remaining-1 := by
    change (c.mem 172-c.mem 8).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,count,unit]; omega),count,unit]
  have sign : (x-c.mem 8).msb = decide (remaining=1) := by
    rw [signed_compare _ _ (by omega) (by omega),xval,unit]
    have eq : remaining-1 < 1 ↔ remaining = 1 := by omega
    simp only [eq]
  let a := c.assign 172 x
  let b := a.assign 173 (x-c.mem 8)
  have first : step Q ω c = a := by simp [step,pc,fetch0,a,x]
  have apc : a.pc = base+1 := by simp [a,Config.assign,pc]
  have second : step Q ω a = b := by
    rw [step,apc,fetch1]
    simp [a,b,Config.assign]
  have bpc : b.pc = base+2 := by simp [a,b,Config.assign,pc,Nat.add_assoc]
  have test : (b.mem 173).msb = decide (remaining=1) := by
    simpa [a,b,Config.assign] using sign
  have pair : run Q ω c 2 = b := by
    change run Q ω c (1+1) = _
    rw [run_succ,run_succ,run_zero,first,second]
  have writes (r : ℕ) (h₁ : r ≠ 172) (h₂ : r ≠ 173) : b.mem r=c.mem r := by
    simp [a,b,Config.assign,Function.update_of_ne h₁,Function.update_of_ne h₂]
  have val : (b.mem 172).toNat = remaining-1 := by simpa [a,b,Config.assign] using xval
  dsimp only
  by_cases last : remaining=1
  · rw [if_pos last,if_pos last,show (3:ℕ)=2+1 from rfl,run_succ,pair]
    simp [step,bpc,fetch2,test,last]
    exact ⟨by simpa [last] using val,rfl,rfl,rfl,writes,rfl⟩
  · let e := {b with pc := base+3}
    have third : step Q ω b = e := by
      simp [step,bpc,fetch2,test,last,e,Nat.add_assoc]
    have fourth : step Q ω e = {b with pc := again} := by
      simp [step,e,fetch3]
    rw [if_neg last,if_neg last,show (4:ℕ)=(2+1)+1 from rfl,run_succ,run_succ,pair,third,fourth]
    exact ⟨rfl,val,rfl,rfl,rfl,writes,rfl⟩

end ExactPatternStream.MachineProof
end

/- Stage.PatternCountingControl -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

private theorem lemma92PatternCountingControl_counting_untouched (u : ℕ) (h : 12 < u) : u∉regCells trainingDoneOps := by
  rw [training_done_charge]; simp only [Finset.mem_insert,Finset.mem_singleton]; omega

attribute [local irreducible] DynBrooks.run

theorem counting_round_control {w σ m p : ℕ} [NeZero p] (pre post : Program) (promote finish : ℕ)
    (ω : Tape w) (f : Config w) (a : ZMod p) (x y : Fin σ) (n left : ℕ)
    (pc : f.pc=pre.length) (input : f.input=[x.val+1]) (unit : f.mem 8=1)
    (symbolFit : σ ≤ 2^w) (digitFit : x.val+1 < 2^w) (digit : x.val+1 < p)
    (prime : (f.mem 17).toNat=p) (zeroLen : f.mem 4=0) (zeroVal : f.mem 5=0)
    (count : (f.mem 172).toNat=left) (positive : 0 < left) (cap : 2*left < 2^w) :
    let entry := pre.length
    let Q := pre++countingRoundCode entry promote finish++post
    let enc := packedLabelWord w σ m 0
    let next := probeRead (.counting .guard (.raw y.val) n) (.raw x.val)
    let target := if next.locked then promote else if left=1 then finish else entry
    let cells := Finset.range 174
    trainingProbeRep enc f (.counting .guard (.raw y.val) n) →
      ∃ t,let d := run Q ω f t
        d.pc=target ∧ d.input=[] ∧ d.output=f.output ∧ d.coinPos=f.coinPos ∧
        trainingProbeRep enc d next ∧ d.mem 4=0 ∧ d.mem 5=0 ∧
        (d.mem 172).toNat=(if next.locked then left else left-1) ∧ d.mem 8=1 ∧
        (d.mem 17).toNat=p ∧ (∀ u,12 < u → u≠18 → u≠24 → u≠172 → u≠173 → d.mem u=f.mem u) ∧
        ∀ j ≤ t,(run Q ω f j).written ⊆ f.written∪cells := by
  intro entry Q enc next target cells rep
  let guardCode := trainingLockCode (entry+25) promote
  let phase := patternPhaseCode entry finish
  let suffix := guardCode++phase++post
  have prog : pre++trainingInputCode++firstPatternPacketCode++suffix=Q := by
    simp only [Q,countingRoundCode,guardCode,phase,suffix,List.append_assoc]
  let c := run Q ω f 22
  have facts := counting_pattern_read (m:=m) pre suffix ω f a x y n pc input unit symbolFit digitFit digit prime zeroLen zeroVal rep
  rw [prog] at facts
  obtain ⟨_,_,loc,ins,outs,coin,model,cleared4,cleared5,lock,keep,writes⟩ := facts
  have ll : (pre++trainingInputCode++firstPatternPacketCode).length=entry+22 := by
    simp only [List.length_append,show trainingInputCode.length=2 from rfl,show firstPatternPacketCode.length=20 from rfl,entry]
  have positions (j : ℕ) (hj : j<3) : Q[entry+22+j]?=guardCode[j]? := by
    have z := inline_append (pre++trainingInputCode++firstPatternPacketCode) guardCode (phase++post) j hj
    rw [ll] at z
    simpa only [Q,countingRoundCode,guardCode,phase,List.append_assoc] using z
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at cap; omega)
  have notEight : 8∉regCells trainingDoneOps := by rw [training_done_charge]; decide
  have computed := training_lock_dispatch positions ω c next.locked hw loc lock
    ((keep 8 (by decide) (by decide) notEight).trans unit)
  let t₀ := if next.locked then 3 else 2
  let b := run Q ω c t₀
  obtain ⟨atB,inB,outB,coinB,wB,other⟩ := computed
  change b.pc=(if next.locked then promote else entry+25) at atB
  have protectedB (u : ℕ) (h : 12 < u) (ex : u≠18) (tag : u≠24) : b.mem u=f.mem u :=
    (other u tag).trans (keep u (by omega) ex (lemma92PatternCountingControl_counting_untouched u h))
  have countB : (b.mem 172).toNat=left := (congrArg BitVec.toNat (protectedB 172 (by decide) (by decide) (by decide))).trans count
  have primeB : (b.mem 17).toNat=p := (congrArg BitVec.toNat (protectedB 17 (by decide) (by decide) (by decide))).trans prime
  have unitB : b.mem 8=1 := (other 8 (by decide)).trans ((keep 8 (by decide) (by decide) notEight).trans unit)
  have modelB := training_probe_frame enc next (c:=c) (d:=b) (fun j hj =>
    other j (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)) model
  have wb : b.written ⊆ f.written∪cells := by
    have wc : c.written ⊆ f.written∪cells := by
      rw [show c.written=insert 0 (insert 18 f.written)∪regCells trainingDoneOps from writes]
      rw [training_done_charge]
      simp [cells,Finset.insert_subset_iff,Finset.union_subset,Finset.subset_union_left]
    rw [show b.written=insert 24 c.written from wB]
    exact Finset.insert_subset (Finset.mem_union_right _ (by decide)) wc
  have both : run Q ω f (22+t₀)=b := run_add Q ω f 22 t₀
  cases hl : next.locked with
  | true =>
    refine ⟨22+t₀,?_⟩
    dsimp only
    rw [both]
    refine ⟨by simpa [target,hl] using atB,inB.trans ins,outB.trans outs,coinB.trans coin,
      modelB,(other 4 (by decide)).trans cleared4,(other 5 (by decide)).trans cleared5,
      by simpa [hl] using countB,unitB,primeB,fun z hz h18 h24 _ _ => protectedB z hz h18 h24,?_⟩
    intro j hj
    exact (PackedRAM.run_written_mono Q ω f hj).trans (both ▸ wb)
  | false =>
    have pl : (pre++trainingInputCode++firstPatternPacketCode++guardCode).length=entry+25 := by
      rw [List.length_append,ll]; rfl
    have site (j : ℕ) (hj : j<4) : Q[entry+25+j]?=phase[j]? := by
      have z := inline_append (pre++trainingInputCode++firstPatternPacketCode++guardCode) phase post j hj
      rw [pl] at z
      simpa only [Q,countingRoundCode,guardCode,phase,List.append_assoc] using z
    let t₁ := if left=1 then 3 else 4
    let d := run Q ω b t₁
    have locB : b.pc=entry+25 := by simpa [hl] using atB
    obtain ⟨atD,num,inD,outD,coinD,otherD,wD⟩ := pattern_phase_dispatch site ω b locB
      (unitB ▸ BitVec.toNat_one hw) left countB positive cap
    change d.pc=(if left=1 then finish else entry) at atD
    change (d.mem 172).toNat=left-1 at num
    have full : run Q ω f ((22+t₀)+t₁)=d := by rw [run_add,both]
    have modelD := training_probe_frame enc next (c:=b) (d:=d) (fun j hj =>
      otherD j (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)
        (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)) modelB
    refine ⟨(22+t₀)+t₁,?_⟩
    dsimp only
    rw [full]
    refine ⟨by simpa [target,hl] using atD,inD.trans (inB.trans ins),outD.trans (outB.trans outs),
      coinD.trans (coinB.trans coin),modelD,(otherD 4 (by decide) (by decide)).trans ((other 4 (by decide)).trans cleared4),
      (otherD 5 (by decide) (by decide)).trans ((other 5 (by decide)).trans cleared5),
      by simpa [hl] using num,(otherD 8 (by decide) (by decide)).trans unitB,
      (congrArg BitVec.toNat (otherD 17 (by decide) (by decide))).trans primeB,?_,?_⟩
    · intro z hz h18 h24 h172 h173
      exact (otherD z h172 h173).trans (protectedB z hz h18 h24)
    · intro j hj
      apply (PackedRAM.run_written_mono Q ω f hj).trans
      rw [full,show d.written=insert 173 (insert 172 b.written) from wD]
      exact Finset.insert_subset (Finset.mem_union_right _ (by decide))
        (Finset.insert_subset (Finset.mem_union_right _ (by decide)) wb)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainBootstrapRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_bootstrap_block {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (z : Config w)
    (code : ∀ j < trainBootstrapOps.length,
      Q[z.pc+j]? = trainBootstrapOps[j]?.map Assignment.instr)
    (σ m : ℕ) (alphabet : z.mem 171=BitVec.ofNat w σ) (len : z.mem 172=BitVec.ofNat w m)
    (one : z.mem 8=1) (nonempty : 0 < m) (hw : 0 < w) :
    let d := run Q ω z trainBootstrapOps.length
    d.pc=z.pc+trainBootstrapOps.length ∧ d.input=z.input ∧ d.output=z.output ∧
      d.coinPos=z.coinPos ∧ d.written=z.written ∪ regCells trainBootstrapOps ∧
      d.mem 6=BitVec.ofNat w σ ∧ d.mem 13=1 ∧ d.mem 14=0 ∧
      d.mem 15=BitVec.ofNat w (m+2) ∧ d.mem 3=0 ∧ d.mem 4=0 ∧
      d.mem 5=0 ∧ d.mem 10=0 ∧ d.mem 16=z.mem 16 ∧ d.mem 17=z.mem 17 ∧
      d.mem 171=z.mem 171 ∧ d.mem 172=z.mem 172 ∧
      d.mem 32=BitVec.ofNat w (m-1) := by
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω trainBootstrapOps z code
  refine ⟨pc,inp,out,coin,writes,?_⟩
  rw [mem]
  have fuel : (BitVec.ofNat w m + 1#w) + 1#w = BitVec.ofNat w (m+2) := by
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
  have clock : BitVec.ofNat w m - 1#w = BitVec.ofNat w (m-1) :=
    BitVec.ofNat_sub_ofNat_of_le m 1 (by cases w <;> simp_all) nonempty
  simp [trainBootstrapOps,regEval,Assignment.apply,RegOp.eval,alphabet,len,one,fuel,clock]

end ExactPatternStream.MachineProof
end

/- Stage.StreamHeaderRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem stream_header_block {w σ : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (P T : List (Fin σ))
    (code : ∀ j < 4, Q[j]? = streamHeaderCode[j]?)
    (fitsN : T.length < 2^w) (fitsM : P.length < 2^w) (fitsAlphabet : σ < 2^w) :
    let d := run Q ω (startConfig w P T) 4
    d.pc = 4 ∧ d.input = [] ∧ d.output = [] ∧ d.coinPos = 0 ∧
    (d.mem 170).toNat = T.length ∧ (d.mem 172).toNat = P.length ∧
    (d.mem 171).toNat = σ ∧ d.mem 8 = 1 ∧
    d.written = {8,171,172,170} ∧
    (∀ j, j ∉ ({8,171,172,170} : Finset ℕ) → d.mem j = 0) := by
  have h0 : Q[0]? = some (.read 170) := code 0 (by decide)
  have h1 : Q[1]? = some (.read 172) := code 1 (by decide)
  have h2 : Q[2]? = some (.read 171) := code 2 (by decide)
  have h3 : Q[3]? = some (.one 8) := code 3 (by decide)
  dsimp only
  have eval : run Q ω (startConfig w P T) 4 =
      ⟨4, Function.update (Function.update (Function.update (Function.update
        (fun _ => 0) 170 (BitVec.ofNat w T.length)) 172 (BitVec.ofNat w P.length))
        171 (BitVec.ofNat w σ)) 8 1,
        [],0,[],{8,171,172,170}⟩ := by
    simp [run,Function.iterate_succ_apply',startConfig,initConfig,step,Config.assign,h0,h1,h2,h3]
  rw [eval]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,?_⟩
  · simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fitsN]
  · simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fitsM]
  · simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fitsAlphabet]
  · simp
  · intro j outside
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at outside
    simp [Function.update_of_ne,outside.1,outside.2.1,outside.2.2.1,outside.2.2.2]

end ExactPatternStream.MachineProof
end

/- Stage.FirstPatternRead -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

set_option maxHeartbeats 2000000 in

theorem first_pattern_read_registers {w σ : ℕ} (P T : List (Fin σ)) (post : Program)
    (ω : Tape w) (nonempty : 0 < P.length) (nFit : T.length < 2^w)
    (primeFit : 2*(residualPrime T.length P.length σ : ℕ) < 2^w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (fits : p ≤ 2^w),
      TapeDraw.readWord (fieldWord p w fits) ω = some (x,used) →
      let Q := firstPatternBootCode ++ [.read 18] ++ post
      ∃ d, (streamState Q P T ω 0=some d ∧ d.pc=52 ∧ d.input=[] ∧ d.output=[] ∧ d.coinPos=used ∧
        (d.mem 16).toNat=x.val ∧ (d.mem 17).toNat=p ∧ (d.mem 172).toNat=P.length ∧
        d.mem 6=BitVec.ofNat w σ ∧ d.mem 13=1 ∧ d.mem 14=0 ∧ d.mem 15=BitVec.ofNat w (P.length+2) ∧
        d.mem 3=0 ∧ d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=0 ∧ d.mem 32=BitVec.ofNat w (P.length-1) ∧
        d.written ⊆ Finset.range 174) ∧ d.mem 8=1 ∧
        (d.mem 170).toNat=T.length ∧ (d.mem 171).toNat=σ := by
  intro p x used fits sampled Q
  letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  let c := startConfig w P T
  let a := run Q ω c 4
  have operand := (residual_boot_operands P.length σ T.length).trans_lt primeFit
  have hc : ∀ j < 4, Q[j]?=streamHeaderCode[j]? := by
    intro j hj; interval_cases j <;> rfl
  obtain ⟨locA,inA,outA,coinA,nA,mA,sA,_,wrA,_⟩ :=
    stream_header_block Q ω P T hc nFit (by omega) (by omega)
  have pr : ResidualPrimeBootAt Q 4 := by
    let suffix := fieldCode 35 ++ saveResidualOps.map Assignment.instr ++
      trainBootstrapOps.map Assignment.instr ++ [.read 18] ++ post
    have preLength : streamHeaderCode.length=4 := rfl
    simpa only [Q,firstPatternBootCode,suffix,List.append_assoc,preLength] using
      residual_prime_boot_append streamHeaderCode suffix
  obtain ⟨b,ab,locB,prime,argument,unit,inB,outB,coinB,keepB,wrB⟩ :=
    residual_prime_boot pr ω a locA P.length σ T.length mA sA (by omega) operand primeFit
  have fc : HasFieldCode Q 35 := by intro j hj; interval_cases j <;> rfl
  have cur : b.coinPos=0 := coinB.trans coinA
  have read : TapeDraw.readWord (fieldWord p w fits) (afterWords b.coinPos ω)=some (x,used) := by
    have zero : afterWords b.coinPos ω=ω := by
      funext j; change ω (b.coinPos+j)=ω j; rw [cur,Nat.zero_add]
    rw [zero]; exact sampled
  obtain ⟨locR,residue,curR,inR,outR,keepR,wrR⟩ :=
    inline_field_read fc fits (residualPrime _ _ _).property.two_le ω b locB
      (by rwa [argument]) unit x used read
  let r := run Q ω b (5*(used-1)+4)
  let s := run Q ω r 2
  have sc : ∀ j < saveResidualOps.length,Q[r.pc+j]?=saveResidualOps[j]?.map Assignment.instr := by
    intro j hj; rw [show r.pc=40 from locR]; change j < 2 at hj; interval_cases j <;> rfl
  obtain ⟨locS,memS,inS,outS,coinS,wrS⟩ := reg_circuit Q ω saveResidualOps r sc
  rw [show saveResidualOps.length=2 by rfl] at locS memS inS outS coinS wrS
  change s.mem=regEval saveResidualOps r.mem at memS
  have scopy : s.mem 16=r.mem 3 := by rw [memS]; simp [regEval,saveResidualOps,Assignment.apply,RegOp.eval]
  have sone : s.mem 8=1 := by rw [memS]; rfl
  have skeep (i : ℕ) (ge : 16 < i) : s.mem i=r.mem i := by
    rw [memS]
    simp [saveResidualOps,regEval,Assignment.apply,Function.update_of_ne,show i ≠ 8 by omega,show i ≠ 16 by omega]
  have header (i : ℕ) (hi : 17 < i) : s.mem i=a.mem i :=
    (skeep i (by omega)).trans ((keepR i (by omega) (by omega)).trans (keepB i hi))
  have tc : ∀ j < trainBootstrapOps.length,Q[s.pc+j]?=trainBootstrapOps[j]?.map Assignment.instr := by
    intro j hj; rw [show s.pc=42 from locS.trans (congrArg (·+2) locR)]
    change j < 10 at hj
    interval_cases j <;> rfl
  have alpha : s.mem 171=BitVec.ofNat w σ := by rw [header 171 (by decide),←sA,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have mword : s.mem 172=BitVec.ofNat w P.length := by rw [header 172 (by decide),←mA,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  let d := run Q ω s 10
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro e; rw [e,pow_zero] at operand; omega)
  obtain ⟨locD,inD,outD,coinD,wrD,h6,h13,h14,h15,h3,h4,h5,h10,h16,h17,_,h172,h32⟩ :=
    training_bootstrap_block Q ω s tc σ P.length alpha mword sone nonempty hw
  rw [show trainBootstrapOps.length=10 by rfl] at locD inD outD coinD wrD h6 h13 h14 h15 h3 h4 h5 h10 h16 h17 h172 h32
  have pcD : d.pc=52 := locD.trans (congrArg (·+10) (locS.trans (congrArg (·+2) locR)))
  have inputD : d.input=[] := inD.trans (inS.trans (inR.trans (inB.trans inA)))
  have reached : Reach Q ω c d := (show Reach Q ω c a from ⟨4,rfl⟩).trans
    (ab.trans ((show Reach Q ω b r from ⟨_,rfl⟩).trans
     ((show Reach Q ω r s from ⟨2,rfl⟩).trans ⟨10,rfl⟩)))
  have done : IsCompleted Q d := ⟨⟨18,by rw [pcD]; rfl⟩,inputD⟩
  have finished : streamState Q P T ω 0=some d := by
    change complete Q ω c=some d
    exact reached.complete done
  have quiet : d.output=[] := outD.trans (outS.trans (outR.trans (outB.trans outA)))
  refine ⟨d,?_,?extra⟩
  case extra =>
    have tmem : d.mem=regEval trainBootstrapOps s.mem := (reg_circuit Q ω trainBootstrapOps s tc).2.1
    have keep8 : d.mem 8=1 := by rw [tmem]; simpa [trainBootstrapOps,regEval,Assignment.apply] using sone
    have keep170 : d.mem 170=s.mem 170 := by rw [tmem]; simp [trainBootstrapOps,regEval,Assignment.apply]
    have keep171 : d.mem 171=s.mem 171 := by rw [tmem]; simp [trainBootstrapOps,regEval,Assignment.apply]
    have len170 := header 170 (by decide)
    have alph171 := header 171 (by decide)
    refine ⟨keep8,?_,?_⟩
    · simp only [d,s,r,a,c] at keep170 len170 ⊢
      exact (congrArg (fun z : BitVec w => z.toNat) (keep170.trans len170)).trans nA
    · simp only [d,s,r,a,c] at keep171 alph171 ⊢
      exact (congrArg (fun z : BitVec w => z.toNat) (keep171.trans alph171)).trans sA
  apply And.intro finished
  apply And.intro pcD
  apply And.intro inputD
  apply And.intro quiet
  apply And.intro (coinD.trans (coinS.trans (curR.trans (by rw [cur,Nat.zero_add]))))
  have baseValue : (d.mem 16).toNat=x.val := by
    simp only [d,s,r] at h16 scopy residue ⊢
    exact (congrArg (fun z : BitVec w => z.toNat) (h16.trans scopy)).trans residue
  apply And.intro baseValue
  have primeValue : (d.mem 17).toNat=p := by
    have sm := skeep 17 (by decide)
    have rm := keepR 17 (by decide) (by decide)
    simp only [d,s,r] at h17 sm rm ⊢
    exact (congrArg (fun z : BitVec w => z.toNat) (h17.trans (sm.trans rm))).trans prime
  apply And.intro primeValue
  have lengthValue : (d.mem 172).toNat=P.length := by
    have hl := header 172 (by decide)
    simp only [d,s,r,a,c] at h172 hl ⊢
    exact (congrArg (fun z : BitVec w => z.toNat) (h172.trans hl)).trans mA
  apply And.intro lengthValue
  simp only [d]
  apply And.intro h6
  apply And.intro h13
  apply And.intro h14
  apply And.intro h15
  apply And.intro h3
  apply And.intro h4
  apply And.intro h5
  apply And.intro h10
  apply And.intro h32
  have capA : a.written ⊆ Finset.range 174 := by rw [show a.written=_ from wrA]; decide
  have capB := wrB.trans (Finset.union_subset capA (by decide : Finset.range 6 ∪ {17} ⊆ Finset.range 174))
  have capR := (wrR _ le_rfl).trans (Finset.union_subset capB (by decide : ({3,4,5} : Finset ℕ) ⊆ Finset.range 174))
  have capS : s.written ⊆ Finset.range 174 := by
    change s.written=r.written∪regCells saveResidualOps at wrS
    rw [wrS]; exact Finset.union_subset capR (by decide)
  rw [wrD]; exact Finset.union_subset capS (by decide)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPatternLabel -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem first_pattern_label {w σ : ℕ} (P T : List (Fin σ)) (post : Program)
    (ω : Tape w) (nonempty : 0 < P.length) (nFit : T.length < 2^w)
    (primeFit : 2*(residualPrime T.length P.length σ : ℕ) < 2^w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (fits : p ≤ 2^w),
      TapeDraw.readWord (fieldWord p w fits) ω = some (x,used) →
      let Q := firstPatternBootCode ++ [.read 18] ++ (.sub 0 18 8 :: post)
      ∃ d, streamState Q P T ω 0=some d ∧
        let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
        e.pc=54 ∧ e.input=[] ∧ e.output=[] ∧ e.coinPos=used ∧
          (e.mem 0).toNat=(P[0]'nonempty).val ∧ (e.mem 18).toNat=(P[0]'nonempty).val+1 ∧
          (e.mem 16).toNat=x.val ∧ (e.mem 17).toNat=p ∧ (e.mem 170).toNat=T.length ∧
          (e.mem 171).toNat=σ ∧ (e.mem 172).toNat=P.length ∧
          (∀ i, i ≠ 0 → i ≠ 18 → e.mem i=d.mem i) ∧
          e.written=insert 0 (insert 18 d.written) ∧ e.written ⊆ Finset.range 174 := by
  intro p x used fits read Q
  obtain ⟨d,⟨done,pc,_,out,cur,seed,modulus,len,_,_,_,_,_,_,_,_,_,cap⟩,unit,high,alphabet⟩ :=
    first_pattern_read_registers P T (.sub 0 18 8 :: post) ω nonempty nFit primeFit x used fits read
  let symbol := (P[0]'nonempty).val
  have packet : (streamWords P T).getD 0 0=symbol+1 := by
    cases P with
    | nil => simp at nonempty
    | cons x xs => rfl
  have operand := (residual_boot_operands P.length σ T.length).trans_lt primeFit
  have below : symbol < σ := (P[0]'nonempty).isLt
  have wordFit : symbol+1 < 2^w := by omega
  let b := feed d [(streamWords P T).getD 0 0]
  have code : ∀ i < trainingInputCode.length,Q[b.pc+i]?=trainingInputCode[i]? := by
    intro i hi
    change Q[d.pc+i]?=_
    rw [pc]
    change i < 2 at hi
    interval_cases i <;> rfl
  obtain ⟨loc,input,output,coin,label,word,foot,keep⟩ :=
    training_input_read Q ω b code symbol [] (by change [_]=[_]; rw [packet]) unit wordFit
  let e := run Q ω b 2
  have carry (i : ℕ) (h0 : i ≠ 0) (h18 : i ≠ 18) : (e.mem i).toNat=(d.mem i).toNat :=
    congrArg (fun z : BitVec w => z.toNat) (keep i h0 h18)
  have charged : e.written=insert 0 (insert 18 d.written) := foot
  refine ⟨d,done,loc.trans (congrArg (·+2) pc),input,output.trans out,coin.trans cur,?_,word,
    (carry 16 (by decide) (by decide)).trans seed,(carry 17 (by decide) (by decide)).trans modulus,
    (carry 170 (by decide) (by decide)).trans high,(carry 171 (by decide) (by decide)).trans alphabet,
    (carry 172 (by decide) (by decide)).trans len,keep,charged,?_⟩
  · change (e.mem 0).toNat=symbol
    change e.mem 0=BitVec.ofNat w symbol at label
    rw [label,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change e.written ⊆ _
    rw [charged]
    exact Finset.insert_subset_iff.mpr ⟨by decide,Finset.insert_subset_iff.mpr ⟨by decide,cap⟩⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternCountingPrefix -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

private theorem lemma92PatternCountingPrefix_input_word {σ : ℕ} (P T : List (Fin σ)) (j : ℕ) (hj : j< P.length) :
    (streamWords P T).getD j 0=(P[j]'hj).val+1 := by
  simp only [streamWords,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]

attribute [local irreducible] DynBrooks.run

theorem counting_wait_step_header {w σ p ph dst used j : ℕ} [NeZero p] (P T : List (Fin σ))
    (pre post : Program) (promote finish : ℕ) (ω : Tape w) (a : ZMod p) (head : Fin σ)
    (dstHigh : 174 ≤ dst) (R : Finset ℕ) (low : Finset.range 174⊆R)
    (more : j+1< P.length) (word : σ<2^w) (digit : σ< p) (cap : 2*P.length<2^w)
    (same : (P[j]'(by omega))=head) :
    let Q := pre++countingRoundCode pre.length promote finish++post
    ∀ c,streamState Q P T ω j=some c →
      CountingWait p ph P.length dst pre.length used a.val head R j c →
      ∃ d,streamState Q P T ω (j+1)=some d ∧
        CountingWait p ph P.length dst pre.length used a.val head R (j+1) d ∧
        ∀ u,(u=170 ∨ u=171) ∨ 174 ≤ u → d.mem u=c.mem u := by
  intro Q c init old
  let f := feed c [(streamWords P T).getD j 0]
  have inp : f.input=[head.val+1] := by
    change [(streamWords P T).getD j 0]=_
    rw [lemma92PatternCountingPrefix_input_word P T j (by omega),same]
  have fits : head.val+1 < 2^w := (Nat.succ_le_of_lt head.isLt).trans_lt word
  have smallDigit : head.val+1< p := (Nat.succ_le_of_lt head.isLt).trans_lt digit
  obtain ⟨t,h⟩ := counting_round_control (m:=P.length) pre post promote finish ω f a head head j
    (P.length-j) old.pc inp old.unit word.le fits smallDigit old.residual old.clearCount old.clearValue
    old.remaining (by omega) (by omega) old.probe
  let d := run Q ω f t
  have eq : probeRead (.counting .guard (.raw head.val) j) (.raw head.val)=.counting .guard (.raw head.val) (j+1) := by
    simp [probeRead]
  rw [eq] at h
  simp only [Probe.locked,Bool.false_eq_true,if_false,if_neg (show P.length-j≠1 by omega)] at h
  obtain ⟨pos,empty,outputs,coins,model,len,val,remaining,unit,prime,keep,bound⟩ := h
  have waiting : Q[pre.length]?=some (.read 18) := by
    have length : (countingRoundCode pre.length promote finish).length=29 := rfl
    have first := inline_append pre (countingRoundCode pre.length promote finish) post 0 (length ▸ (by decide : 0<29))
    rw [Nat.add_zero] at first
    exact first.trans (by rfl)
  have parked : IsCompleted Q d := ⟨⟨18,pos.symm ▸ waiting⟩,empty⟩
  have reached : Reach Q ω f d := ⟨t,rfl⟩
  have done : streamState Q P T ω (j+1)=some d := by
    change (streamState Q P T ω j).bind _=_
    rw [init]
    exact reached.complete parked
  refine ⟨d,done,?_,fun u hu => keep u (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  refine ⟨pos,empty,outputs.trans old.output,coins.trans old.cursor,model,len,val,unit,prime,
    (congrArg BitVec.toNat (keep 16 (by decide) (by decide) (by decide) (by decide) (by decide))).trans old.base,
    (congrArg BitVec.toNat (keep dst (by omega) (by omega) (by omega) (by omega) (by omega))).trans old.prime,
    remaining.trans (by omega),
    (keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.rows,
    (keep 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.fuel,
    (keep 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.clock,?_⟩
  exact (bound t le_rfl).trans (Finset.union_subset old.written low)

theorem counting_wait_run_header {w σ p ph dst used : ℕ} [NeZero p] (P T : List (Fin σ))
    (pre post : Program) (promote finish : ℕ) (ω : Tape w) (a : ZMod p) (head : Fin σ)
    (dstHigh : 174 ≤ dst) (R : Finset ℕ) (low : Finset.range 174⊆R)
    (word : σ<2^w) (digit : σ< p) (cap : 2*P.length<2^w) :
    let Q := pre++countingRoundCode pre.length promote finish++post
    ∀ c,streamState Q P T ω 1=some c → CountingWait p ph P.length dst pre.length used a.val head R 1 c →
    ∀ j,1≤ j → ∀ live : j< P.length, (∀ h (hj : h< j),P[h]'(hj.trans live)=head) →
      ∃ d,streamState Q P T ω j=some d ∧ CountingWait p ph P.length dst pre.length used a.val head R j d ∧
        ∀ u,(u=170 ∨ u=171) ∨ 174 ≤ u → d.mem u=c.mem u := by
  intro Q c ready start j
  induction j with
  | zero => omega
  | succ j ih =>
    intro _ live same
    by_cases first : j=0
    · subst j; exact ⟨c,ready,start,by intros; rfl⟩
    obtain ⟨z,init,old,past⟩ := ih (by omega) (by omega) (fun h hj => same h (by omega))
    obtain ⟨d,done,state,frame⟩ := counting_wait_step_header P T pre post promote finish ω a head dstHigh R low live word digit cap
      (same j (by omega)) z init old
    exact ⟨d,done,state,fun u hu => (frame u hu).trans (past u hu)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedFirstCursor -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem first_cursor_program_eq (bank cache paused : ℕ) (post : Program) :
    firstCursorPrefix bank cache paused++post=firstCursorProgram bank cache paused post := by
  simp only [firstCursorPrefix,firstCursorProgram,List.append_assoc,List.cons_append,List.nil_append]

theorem first_cursor_prefix_length (bank cache paused : ℕ) :
    (firstCursorPrefix bank cache paused).length=235 := by
  have init : firstPatternBootCode.length=52 := rfl
  have call : (hashPrimeCallCode 54 172 171 bank cache).length=55 := rfl
  have calcLen : (parameterCode (109+18) cache).length=80 := rfl
  have storeLen : (storeParameterOps cache).length=2 := rfl
  simp only [firstCursorPrefix,List.length_append,init,List.length_cons,List.length_nil,call,parameterCacheCode,
    List.length_map,copyBank_length,calcLen,storeLen,emptyCursorOps]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedFirstTraining -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow OnlineReport

attribute [local irreducible] DynBrooks.run

theorem first_training_with_cursor_header {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused : ℕ) (low : 174 ≤ bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : cache+3 ≤ paused) (reserved : paused+18 ≤ 512)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (rf : p ≤ 2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (x,used) →
    let Q := firstCursorProgram bank cache paused (firstPatternPacketCode++post)
    let g := w/(2*hashQ (hashB σ P.length))
    ∃ start,streamState Q P T ω 0=some start ∧
      let fed := feed start [(streamWords P T).getD 0 0]
      ∃ t,let z := run Q ω fed t
        z.pc=255 ∧ z.input=[] ∧ z.output=[] ∧ z.coinPos=used ∧
        trainingProbeRep (packedLabelWord w σ P.length 0) z (.counting .guard (.raw (P[0]'hm).val) 1) ∧
        z.mem 4=0 ∧ z.mem 5=0 ∧ z.mem 10=0 ∧
        (z.mem 16).toNat=x.val ∧ (z.mem 17).toNat=p ∧ z.mem 8=1 ∧ (z.mem 172).toNat=P.length ∧
        (z.mem cache).toNat=hashPrime (hashB σ P.length) ∧
        (z.mem (cache+1)).toNat=blockLen σ P.length ∧ (z.mem (cache+2)).toNat=g ∧
        (z.mem (paused+7)).toNat=512 ∧ (z.mem (paused+8)).toNat=g ∧ (z.mem (paused+10)).toNat=0 ∧
        (∀ j ≤ t,(run Q ω fed j).written ⊆ Finset.range 512) ∧
        z.mem 14=0 ∧ z.mem 15=BitVec.ofNat w (P.length+2) ∧ z.mem 32=BitVec.ofNat w (P.length-1) ∧ (z.mem 171).toNat=σ ∧ (z.mem 170).toNat=T.length := by
  intro p x used rf draw Q g
  letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  let leaf := P[0]'hm
  let tail := firstPatternPacketCode++post
  let callback := hashPrimeCallCode 54 172 171 bank cache++(parameterCacheCode 109 bank cache++
    ((emptyCursorOps cache paused).map Assignment.instr++tail))
  have hs : 1 ≤ σ := (Nat.zero_le _).trans_lt leaf.isLt
  obtain ⟨nFit,rCap,_,_⟩ := parameter_bounds hm lengths hn hs alphabet wide
  obtain ⟨start,head,t,loc,ins,outs,cursor,lab,sample,modulus,prime,count,group,ptr,left,zero,back,foot⟩ :=
    first_cursor_from_public k P T tail bank cache paused low cacheHigh pausedHigh reserved
      hm lengths hn alphabet wide ω x used rf draw
  obtain ⟨b,hB,_,_,_,_,_,raw,_,_,textLen,alpha,len,keep,_,_⟩ :=
    first_pattern_label P T callback ω hm nFit rCap x used rf draw
  obtain ⟨a,⟨hA,_,_,_,_,_,_,_,guard,_,rows,fuel,mode,z4,z5,_,clock,_⟩,unit,_,_⟩ :=
    first_pattern_read_registers P T (.sub 0 18 8::callback) ω hm nFit rCap x used rf draw
  have h1 : start=b := Option.some.inj (head.symm.trans hB)
  have h2 : start=a := Option.some.inj (head.symm.trans hA)
  subst b
  subst a
  let fed := feed start [(streamWords P T).getD 0 0]
  let e := run Q ω fed 2
  let f := run Q ω e t
  have initial (i : ℕ) (hi : i < 174) (h0 : i ≠ 0) (h18 : i ≠ 18) : f.mem i=start.mem i :=
    (back i hi).trans (keep i h0 h18)
  have digits : leaf.val+1 < p := by
    have bound := residual_boot_operands P.length σ T.length
    have below := leaf.isLt
    change 4*(P.length+σ) ≤ 2*p at bound
    omega
  let pre := firstCursorPrefix bank cache paused
  have layout : pre++firstPatternPacketCode++post=Q := by
    rw [List.append_assoc]
    exact first_cursor_program_eq bank cache paused tail
  obtain ⟨_,_,pc,inZ,outZ,coinZ,model,clear4,clear5,clear10,frame,writes⟩ :=
    first_pattern_packet (m:=P.length) pre post Q layout ω f x leaf
      (loc.trans (first_cursor_prefix_length bank cache paused).symm)
      ((initial 8 (by decide) (by decide) (by decide)).trans unit) lab
      ((congrArg BitVec.toNat (back 18 (by decide))).trans raw) digits modulus
      ((initial 6 (by decide) (by decide) (by decide)).trans guard)
      ((initial 3 (by decide) (by decide) (by decide)).trans mode)
      ((initial 4 (by decide) (by decide) (by decide)).trans z4)
      ((initial 5 (by decide) (by decide) (by decide)).trans z5) (by omega)
  let z := run Q ω f 20
  change ∀ i∉regCells trainingDoneOps,z.mem i=f.mem i at frame
  have val (i : ℕ) (hi : 12 < i) : (z.mem i).toNat=(f.mem i).toNat := by
    apply congrArg BitVec.toNat
    apply frame
    rw [training_done_charge]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have highReg (i : ℕ) (lo : 12 < i) (hi : i < 174) (h18 : i ≠ 18) : z.mem i=start.mem i := by
    refine (frame i ?_).trans (initial i hi (by omega) h18)
    rw [training_done_charge]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have same : run Q ω fed ((2+t)+20)=z := by rw [run_add,run_add Q ω fed 2 t]
  have usedF : f.written ⊆ Finset.range 512 := foot t le_rfl
  have usedZ : z.written ⊆ Finset.range 512 := by
    change z.written=f.written∪regCells trainingDoneOps at writes
    rw [writes,training_done_charge]
    apply Finset.union_subset usedF
    intro u hu
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at hu ⊢
    omega
  refine ⟨start,head,(2+t)+20,?_⟩
  dsimp only
  rw [same]
  exact ⟨pc.trans (congrArg (·+20) (first_cursor_prefix_length bank cache paused)),
    inZ.trans ins,outZ.trans outs,coinZ.trans cursor,model,clear4,clear5,clear10,
    (val 16 (by decide)).trans sample,(val 17 (by decide)).trans modulus,
    (frame 8 (by rw [training_done_charge]; decide)).trans ((initial 8 (by decide) (by decide) (by decide)).trans unit),
    (val 172 (by decide)).trans ((congrArg BitVec.toNat (back 172 (by decide))).trans len),
    (val _ (by omega)).trans prime,(val _ (by omega)).trans count,(val _ (by omega)).trans group,
    (val _ (by omega)).trans ptr,(val _ (by omega)).trans left,(val _ (by omega)).trans zero,
    fun j hj => (PackedRAM.run_written_mono Q ω fed hj).trans (same ▸ usedZ),
    (highReg 14 (by decide) (by decide) (by decide)).trans rows,
    (highReg 15 (by decide) (by decide) (by decide)).trans fuel,
    (highReg 32 (by decide) (by decide) (by decide)).trans clock,
    (val 171 (by decide)).trans ((congrArg BitVec.toNat (back 171 (by decide))).trans alpha),
    (val 170 (by decide)).trans ((congrArg BitVec.toNat (back 170 (by decide))).trans textLen)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedFirstBoundary -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow OnlineReport

private theorem lemma92SeedFirstBoundary_first_seeded_layout (bank cache paused finish : ℕ) (post : Program) :
    let Q := firstSeededProgram bank cache paused finish post
    (∀ i < 4,Q[255+i]?=(patternPhaseCode 259 finish)[i]?) ∧ Q[259]?=some (.read 18) := by
  let pre := firstCursorPrefix bank cache paused++firstPatternPacketCode
  let phase := patternPhaseCode 259 finish
  have plen : firstPatternPacketCode.length=20 := rfl
  have len : pre.length=255 := by
    rw [show pre.length=(firstCursorPrefix bank cache paused).length+firstPatternPacketCode.length from List.length_append,
      first_cursor_prefix_length,plen]
  have width : (pre++phase).length=259 := by rw [List.length_append,len]; rfl
  have normalized : firstSeededProgram bank cache paused finish post=pre++phase++(.read 18::post) := by
    rw [firstSeededProgram,←first_cursor_program_eq]
    simp only [pre,phase,List.append_assoc]
  intro Q
  constructor
  · intro i hi
    change (firstSeededProgram bank cache paused finish post)[255+i]?=_
    rw [normalized,←len]
    exact inline_append pre phase (.read 18::post) i hi
  · change (firstSeededProgram bank cache paused finish post)[259]?=_
    rw [normalized,←width,List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl

theorem first_seeded_boundary_header {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused finish : ℕ) (low : 174 ≤ bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : cache+3 ≤ paused) (reserved : paused+18 ≤ 512)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (small : T.length ≤ 2*P.length)
    (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (rf : p ≤ 2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (x,used) →
    let Q := firstSeededProgram bank cache paused finish post
    let g := w/(2*hashQ (hashB σ P.length))
    ∃ d,streamState Q P T ω 1=some d ∧ d.pc=259 ∧ d.input=[] ∧ d.output=[] ∧ d.coinPos=used ∧
      trainingProbeRep (packedLabelWord w σ P.length 0) d (.counting .guard (.raw (P[0]'hm).val) 1) ∧
      d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=0 ∧
      (d.mem 16).toNat=x.val ∧ (d.mem 17).toNat=p ∧ (d.mem 172).toNat=P.length-1 ∧
      (d.mem cache).toNat=hashPrime (hashB σ P.length) ∧ (d.mem (cache+1)).toNat=blockLen σ P.length ∧
      (d.mem (cache+2)).toNat=g ∧ (d.mem (paused+7)).toNat=512 ∧ (d.mem (paused+8)).toNat=g ∧
      (d.mem (paused+10)).toNat=0 ∧ d.written ⊆ Finset.range 512 ∧
      d.mem 8=1 ∧ d.mem 14=0 ∧ d.mem 15=BitVec.ofNat w (P.length+2) ∧ d.mem 32=BitVec.ofNat w (P.length-1) ∧ (d.mem 171).toNat=σ ∧ (d.mem 170).toNat=T.length := by
  intro p x used rf draw Q g
  let tail := patternPhaseCode 259 finish++(.read 18::post)
  obtain ⟨start,head,t,loc,ins,outs,coin,model,zero4,zero5,zero10,sample,prime,unit,len,ph,count,group,ptr,left,active,foot,rows,fuel,clock,alpha,textLen⟩ :=
    first_training_with_cursor_header k P T tail bank cache paused low cacheHigh pausedHigh reserved
      hm lengths hn alphabet wide ω x used rf draw
  let base := feed start [(streamWords P T).getD 0 0]
  let c := run Q ω base t
  have hs : 1 ≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  obtain ⟨_,_,_,sumFit,_,_,hw,_⟩ := parameter_bounds hm lengths hn hs alphabet wide
  have safe : 2*P.length < 2^w := by omega
  have next := pattern_phase_dispatch (lemma92SeedFirstBoundary_first_seeded_layout bank cache paused finish post).1 ω c loc
    (unit ▸ BitVec.toNat_one hw) P.length len hm safe
  simp only [if_neg (show P.length≠1 by omega)] at next
  obtain ⟨pc,remaining,inD,outD,coinD,frame,writes⟩ := next
  let d := run Q ω c 4
  have reach : Reach Q ω base d := ⟨t+4,run_add Q ω base t 4⟩
  have waiting : IsCompleted Q d :=
    ⟨⟨18,pc.symm ▸ (lemma92SeedFirstBoundary_first_seeded_layout bank cache paused finish post).2⟩,inD.trans ins⟩
  change streamState Q P T ω 0=some start at head
  have done : streamState Q P T ω 1=some d := by
    change (streamState Q P T ω 0).bind _=_
    rw [head]
    exact reach.complete waiting
  have val (i : ℕ) (h : i≠172) (h' : i≠173) : (d.mem i).toNat=(c.mem i).toNat :=
    congrArg BitVec.toNat (frame i h h')
  have rep := training_probe_frame (packedLabelWord w σ P.length 0)
    (.counting .guard (.raw (P[0]'hm).val) 1) (c:=c) (d:=d)
    (fun j hj => frame j (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)
      (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)) model
  refine ⟨d,done,pc,inD.trans ins,outD.trans outs,coinD.trans coin,rep,
    (frame 4 (by decide) (by decide)).trans zero4,(frame 5 (by decide) (by decide)).trans zero5,
    (frame 10 (by decide) (by decide)).trans zero10,(val 16 (by decide) (by decide)).trans sample,
    (val 17 (by decide) (by decide)).trans prime,remaining,(val _ (by omega) (by omega)).trans ph,
    (val _ (by omega) (by omega)).trans count,(val _ (by omega) (by omega)).trans group,
    (val _ (by omega) (by omega)).trans ptr,(val _ (by omega) (by omega)).trans left,
    (val _ (by omega) (by omega)).trans active,?_,
    (frame 8 (by decide) (by decide)).trans unit,(frame 14 (by decide) (by decide)).trans rows,
    (frame 15 (by decide) (by decide)).trans fuel,(frame 32 (by decide) (by decide)).trans clock,(val 171 (by decide) (by decide)).trans alpha,
    (val 170 (by decide) (by decide)).trans textLen⟩
  change d.written=insert 173 (insert 172 c.written) at writes
  rw [writes]
  exact Finset.insert_subset (by simp) (Finset.insert_subset (by simp) (foot t le_rfl))

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateNoChangeExit -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow

attribute [local irreducible] DynBrooks.run

theorem seeded_no_change_exit {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused promote finish : ℕ) (low : 174≤ bank) (cacheHigh : bank+18≤ cache)
    (pausedHigh : cache+3≤ paused) (reserved : paused+18≤512)
    (hm : 1≤ P.length) (lengths : P.length≤ T.length) (small : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length≤ w) (ω : Tape w) :
    let p : ℕ:=residualPrime T.length P.length σ
    letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    let Q:=seededCountingProgram bank cache paused promote finish post
    let head:=P[0]'hm
    let j:=P.length-1
    P=List.replicate P.length head →
    ∀ (a : ZMod p) (used : ℕ) (rf : p≤2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (a,used) →
    ∃ c t,streamState Q P T ω j=some c ∧
      let f:=feed c [(streamWords P T).getD j 0]
      let z:=run Q ω f t
      z.pc=finish ∧ z.input=[] ∧ z.output=[] ∧ z.coinPos=used ∧
      z.mem 1=BitVec.ofNat w head.val ∧ z.mem 2=BitVec.ofNat w P.length ∧ z.mem 8=1 ∧
      z.mem 32=BitVec.ofNat w (P.length-1) ∧ (z.mem 171).toNat=σ ∧
      ∀ u≤ t,(run Q ω f u).written⊆Finset.range 512 := by
  intro p Q head j eqP a used rf ok
  letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  let ph:=hashPrime (hashB σ P.length)
  have pos : 1≤ j:=by dsimp [j];omega
  have live : j< P.length:=by dsimp [j];omega
  have atHead (i : ℕ) (hi : i< P.length) : P[i]=head:=by
    have h:=congrArg (fun xs=> xs[i]?) eqP
    simpa only [List.getElem?_eq_getElem hi,List.getElem?_replicate,if_pos hi,Option.some.injEq] using h
  have same (i : ℕ) (hi : i< j) : P[i]'(hi.trans live)=head:=atHead i _
  let pre := seededCountPrefix bank cache paused finish
  have plen : pre.length=259 := by
    change (firstCursorPrefix bank cache paused++firstPatternPacketCode++patternPhaseCode 259 finish).length=259
    simp only [List.length_append,first_cursor_prefix_length,show firstPatternPacketCode.length=20 from rfl,
      show (patternPhaseCode 259 finish).length=4 from rfl]
  let rest := Instr.sub 0 18 8 :: (firstPatternPacketCode++trainingLockCode (259+25) promote++
    patternPhaseCode 259 finish++post)
  have bootProgram : firstSeededProgram bank cache paused finish rest=Q := by
    rw [firstSeededProgram,←first_cursor_program_eq]
    simp only [Q,seededCountingProgram,seededCountPrefix,rest,countingRoundCode,trainingInputCode,List.append_assoc,
      List.nil_append,List.cons_append]
  have asLoop : pre++countingRoundCode pre.length promote finish++post=Q := by rw [plen]; rfl
  obtain ⟨d₀,done₀,pc₀,in₀,out₀,cur₀,probe₀,c4,c5,_,base₀,p₀,count₀,ph₀,n₀,g₀,addr₀,free₀,val₀,charge₀,
    unit₀,rows₀,fuel₀,clock₀,alpha₀,textLen₀⟩ :=
    first_seeded_boundary_header k P T rest bank cache paused finish low cacheHigh pausedHigh reserved
      hm lengths small hn alphabet wide ω a used rf ok
  rw [bootProgram,←asLoop] at done₀
  have start : CountingWait p ph P.length cache pre.length used a.val head (Finset.range 512) 1 d₀ :=
    ⟨pc₀.trans plen.symm,in₀,out₀,cur₀,probe₀,c4,c5,unit₀,p₀,base₀,ph₀,count₀,rows₀,fuel₀,clock₀,charge₀⟩
  have hs : 1 ≤ σ := (Nat.zero_le _).trans_lt head.isLt
  obtain ⟨_,rc,_,wc,_⟩ := parameter_bounds hm lengths hn hs alphabet wide
  have hashBound := residual_boot_operands P.length σ T.length
  have symbolFit : σ<2^w := by omega
  have digit : σ< p := by omega
  have limit : 2*P.length<2^w := by omega
  have lowArea : Finset.range 174 ⊆ Finset.range 512 := Finset.range_mono (by decide)
  obtain ⟨c,done,wait,stable⟩ := counting_wait_run_header P T pre post promote finish ω a head
    (by omega : 174 ≤ cache) (Finset.range 512) lowArea symbolFit digit limit d₀ done₀ start j pos live same
  let f := feed c [(streamWords P T).getD j 0]
  let x := P[j]'live
  have input : f.input=[x.val+1] := by
    change [(streamWords P T).getD j 0]=_
    simp only [streamWords,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_append_left live,
      List.getElem?_eq_getElem live,Option.map_some,Option.getD_some,x]
  have result : probeRead (.counting .guard (.raw head.val) j) (.raw x.val)=.counting .guard (.raw head.val) (j+1):=by
    simp only [x,atHead j live,probeRead,if_pos rfl,if_true]
  obtain ⟨t,facts⟩ := counting_round_control (m:=P.length) pre post promote finish ω f a x head j
    (P.length-j) wait.pc input wait.unit symbolFit.le ((Nat.succ_le_of_lt x.isLt).trans_lt symbolFit)
    ((Nat.succ_le_of_lt x.isLt).trans_lt digit) wait.residual wait.clearCount wait.clearValue wait.remaining
    (by omega) (by omega) wait.probe
  rw [asLoop,result] at facts
  simp only [Probe.locked,if_false,if_pos (by dsimp [j];omega : P.length-j=1)] at facts
  obtain ⟨pc,empty,output,cursor,rep,clear4,clear5,count,unit,prime,keep,bound⟩ := facts
  have countEq : j+1=P.length:=by dsimp [j];omega
  obtain ⟨_,_,first,runCount⟩:=rep
  refine ⟨c,t,asLoop ▸ done,pc,empty,output.trans wait.output,cursor.trans wait.cursor,
    first.trans (packed_raw_label w σ P.length head.val head.isLt),countEq ▸ runCount,unit,
    (keep 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wait.clock,?_,?_⟩
  · exact (congrArg BitVec.toNat ((keep 171 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (stable 171 (by decide)))).trans alpha₀
  · intro u hu
    exact (bound u hu).trans (Finset.union_subset wait.written lowArea)

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow

theorem solution {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused promote finish : ℕ) (low : 174≤ bank) (cacheHigh : bank+18≤ cache)
    (pausedHigh : cache+3≤ paused) (reserved : paused+18≤512)
    (hm : 1≤ P.length) (lengths : P.length≤ T.length) (small : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length≤ w) (ω : Tape w) :
    let p : ℕ:=residualPrime T.length P.length σ
    letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    let Q:=seededCountingProgram bank cache paused promote finish post
    let head:=P[0]'hm
    let j:=P.length-1
    P=List.replicate P.length head →
    ∀ (a : ZMod p) (used : ℕ) (rf : p≤2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (a,used) →
    ∃ c t,streamState Q P T ω j=some c ∧
      let f:=feed c [(streamWords P T).getD j 0]
      let z:=run Q ω f t
      z.pc=finish ∧ z.input=[] ∧ z.output=[] ∧ z.coinPos=used ∧
      z.mem 1=BitVec.ofNat w head.val ∧ z.mem 2=BitVec.ofNat w P.length ∧ z.mem 8=1 ∧
      z.mem 32=BitVec.ofNat w (P.length-1) ∧ (z.mem 171).toNat=σ ∧
      ∀ u≤ t,(run Q ω f u).written⊆Finset.range 512 :=
  @ExactPatternStream.ImplementationProof.seeded_no_change_exit σ w k P T post bank cache paused promote finish low cacheHigh pausedHigh reserved hm lengths small hn alphabet wide ω
