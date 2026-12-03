-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.first_cursor_from_public
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:49:37.444531+00:00
-- url     : https://prove2.me/submissions/44b87ce4-ac67-4efb-bb87-fb4738e13f78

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

/- Stage.WordWidthRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92WordWidthRAM_moving_bit {j w : ℕ} (h : j< w) :
    (BitVec.ofNat w (2^j)).msb=decide (w-1≤ j) := by
  rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (Nat.pow_le_pow_iff_right (by decide : 1<2) (n:=w-1) (m:=j))

private theorem lemma92WordWidthRAM_width_at {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (j : ℕ) (lower : j< w) : lemma92WordWidthRAM_WidthAt (run widthCode ω c (3+4*j)) j := by
  induction j with
  | zero => simp [lemma92WordWidthRAM_WidthAt,run,Function.iterate_succ_apply',step,widthCode,Config.assign,pc]
  | succ j ih =>
    let d:=run widthCode ω c (3+4*j)
    obtain ⟨entry,bit,counter,unit⟩:=ih (by omega)
    change d.pc=3 at entry
    change d.mem 0=BitVec.ofNat w (2^j) at bit
    change d.mem 1=BitVec.ofNat w (j+1) at counter
    change d.mem 2=1 at unit
    have sign : (d.mem 0).msb=false := by
      rw [bit,lemma92WordWidthRAM_moving_bit (by omega),decide_eq_false (by omega)]
    have nextbit : d.mem 0+d.mem 0=BitVec.ofNat w (2^(j+1)) := by
      rw [bit,←BitVec.ofNat_add,pow_succ,Nat.mul_two]
    have nextcount : d.mem 1+d.mem 2=BitVec.ofNat w (j+1+1) := by
      rw [counter,unit]; exact (BitVec.ofNat_add (j+1) 1).symm
    rw [show 3+4*(j+1)=(3+4*j)+4 by omega,run_add]
    change lemma92WordWidthRAM_WidthAt (run widthCode ω d 4) (j+1)
    simp [lemma92WordWidthRAM_WidthAt,run,Function.iterate_succ_apply',step,widthCode,Config.assign,entry,sign,
      nextbit,nextcount,unit,counter,BitVec.ofNat_add]

theorem width_read {w : ℕ} (hw : 0< w) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0) :
    let z:=run widthCode ω c ((3+4*(w-1))+1)
    z.pc=7 ∧ (z.mem 1).toNat=w := by
  let j:=w-1
  let d:=run widthCode ω c (3+4*j)
  have hj : j< w := by dsimp [j]; omega
  obtain ⟨entry,bit,counter,_⟩:=lemma92WordWidthRAM_width_at ω c pc j hj
  change d.pc=3 at entry
  change d.mem 0=BitVec.ofNat w (2^j) at bit
  change d.mem 1=BitVec.ofNat w (j+1) at counter
  have sign : (d.mem 0).msb=true := by rw [bit,lemma92WordWidthRAM_moving_bit hj,decide_eq_true (by rfl)]
  have result : (d.mem 1).toNat=w := by
    rw [counter,show j+1=w by dsimp [j]; omega,BitVec.toNat_ofNat,Nat.mod_eq_of_lt Nat.lt_two_pow_self]
  dsimp only
  rw [run_succ]
  change (step widthCode ω d).pc=7 ∧ ((step widthCode ω d).mem 1).toNat=w
  simp [step,widthCode,entry,sign,result]

theorem width_space {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run widthCode ω c t).written⊆c.written∪Finset.range 3 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I h
  simp only [widthCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]

end ExactPatternStream.MachineProof
end

/- Stage.HeaderWordWidth -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_header_word_width {Q : Program} {entry w : ℕ} (code : AtBoundary Q widthCode entry 7)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry) (hw : 0 < w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+7 ∧ (d.mem 1).toNat=w ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 2 < i → d.mem i=c.mem i) ∧ d.written ⊆ c.written∪Finset.range 3 := by
  have one (z : Config w) : let d := step widthCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ i, 2 < i → d.mem i=z.mem i) := by
    cases eqn : widthCode[z.pc]? with
    | none => simp [step,eqn]
    | some i =>
      have ins := List.mem_of_getElem? eqn
      simp only [widthCode,List.mem_cons,List.not_mem_nil,or_false] at ins
      rcases ins with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,eqn,Config.assign] <;> first
        | split <;> simp
        | intro i hi; apply Function.update_of_ne; omega
  let c₀ := {c with pc:=0}
  have lifts : atBase entry c₀=c := by cases c; simp_all [c₀,atBase]
  let t := 3+4*(w-1)+1
  let z := run widthCode ω c₀ t
  have frame (j : ℕ) : let y := run widthCode ω c₀ j
      y.input=c₀.input ∧ y.output=c₀.output ∧ y.coinPos=c₀.coinPos ∧
      (∀ i, 2 < i → y.mem i=c₀.mem i) := by
    induction j with
    | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨a,b,d,h⟩ := one (run widthCode ω c₀ j)
      rw [run_succ]
      exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2.1,fun i hi => (h i hi).trans (ih.2.2.2 i hi)⟩
  obtain ⟨loc,read⟩ := width_read hw ω c₀ rfl
  obtain ⟨s,done,_⟩ := inline_to_halt code (by decide) (by decide) ω c₀ z ⟨t,rfl⟩ loc
  rw [lifts] at done
  obtain ⟨ins,outs,cur,keep⟩ := frame t
  exact ⟨atBase entry z,⟨s,done⟩,congrArg (entry+·) loc,read,ins,outs,cur,keep,width_space ω c₀ t⟩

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

/- Stage.HashPrimeThreshold -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem hash_length_register {w : ℕ} (mem : ℕ→BitVec w) (m σ : ℕ)
    (h : mem 3=BitVec.ofNat w (Nat.clog 2 (m+σ))) :
    regEval hashLengthOps mem 0=BitVec.ofNat w (bigL σ m) := by
  simp only [hashLengthOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,
    Function.update_self,RegOp.eval,h,←BitVec.ofNat_add]
  unfold bigL
  congr 1 <;> omega

theorem hash_trial_register {w k : ℕ} (mem : ℕ→BitVec w) (kpos : 0 < k)
    (fit : 2^(8*k) < 2^w) (power : mem 2=BitVec.ofNat w (2^k)) :
    (regEval hashTrialOps mem 1).toNat=2^(8*k-1)-1 := by
  let t := 2^(8*k-1)
  have exp : (8*k-1)+1=8*k := by omega
  have twice : 2^(8*k)=t*2 := by dsimp [t]; rw [←pow_succ,exp]
  have pos : 1 ≤ t := Nat.two_pow_pos _
  have tf : t*2 < 2^w := twice ▸ fit
  have hf : 2 < 2^w := by omega
  have divided : BitVec.ofNat w (2^(8*k))/BitVec.ofNat w 2=BitVec.ofNat w t := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt (by omega : t < 2^w),twice]
    omega
  have exponent : k+k+(k+k)+(k+k+(k+k))=8*k := by omega
  have two : BitVec.ofNat w 1+BitVec.ofNat w 1=BitVec.ofNat w 2 := by rw [←BitVec.ofNat_add]
  have stage : regEval hashTrialOps mem 1=BitVec.ofNat w (2^(8*k))/BitVec.ofNat w 2-BitVec.ofNat w 1 := by
    simp [hashTrialOps,regEval,Assignment.apply,RegOp.eval,power,BitVec.ofNat_mul_ofNat,←pow_add,exponent,two]
  rw [stage,divided,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) pos,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem hash_threshold_fits (m σ w : ℕ) (nontrivial : 2 ≤ m+σ)
    (signed : 2*hashPrime (hashB σ m) < 2^w) :
    1 < bigL σ m ∧ 0 < Nat.clog 2 (bigL σ m) ∧
    4*bigL σ m < 2^w ∧ 2^(8*Nat.clog 2 (bigL σ m)) < 2^w ∧
    hashQ (hashB σ m)=8*Nat.clog 2 (bigL σ m) := by
  let L := bigL σ m
  let k := Nat.clog 2 L
  have pos : 0 < Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) nontrivial
  have large : 1 < L := by change 1 < 8*Nat.clog 2 (m+σ); omega
  have kpos : 0 < k := Nat.clog_pos (by decide) large
  have width : hashQ (hashB σ m)=8*k := by change 16*k/2=8*k; omega
  have exp : (8*k-1)+1 = 8*k := by omega
  have primeLo : 2^(8*k-1) ≤ hashPrime (hashB σ m) := by
    rw [←width]
    exact (Nat.find_spec (Nat.exists_infinite_primes (2^(hashQ (hashB σ m)-1)))).1
  have outer : 2^(8*k) < 2^w := by
    have twice := Nat.mul_le_mul_right 2 primeLo
    rw [←pow_succ,exp] at twice
    omega
  have cover : L ≤ 2^k := Nat.le_pow_clog (by decide) _
  have extra : k+2 ≤ 8*k := by omega
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) extra
  rw [pow_add] at grow
  norm_num at grow
  exact ⟨large,kpos,by change 4*L < 2^w; omega,outer,width⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedParameterLog -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem run_parameter_log {Q : Program} {entry w dst x : ℕ} {prep : List Assignment}
    (code : ParameterLogAt Q entry prep dst) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (arg : (regEval prep c.mem 0).toNat=x) (pos : 0 < x) (cap : 4*x < 2^w)
    (small : regCells prep ⊆ Finset.range 18) (fixed : dst < 18) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+prep.length+10 ∧
      (∀ i, 4 < i → d.mem i=Function.update (regEval prep c.mem) dst (BitVec.ofNat w (Nat.clog 2 x)) i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written ⊆ c.written∪Finset.range 18 := by
  let a := run Q ω c prep.length
  obtain ⟨locA,memA,inA,outA,curA,wrA⟩ := reg_circuit Q ω prep c (pc.symm ▸ code.prepare)
  change a.mem=regEval prep c.mem at memA
  obtain ⟨b,ab,locB,_,logarithm,inB,outB,curB,wrB,otherB⟩ :=
    inline_clog code.logarithm ω a (locA.trans (congrArg (·+prep.length) pc)) (by rw [memA]; exact arg) pos cap
  let d := b.assign dst (b.mem 3)
  have save : step Q ω b=d := by rw [step,locB,code.save]; simp [d]
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨prep.length,rfl⟩).trans (ab.trans ⟨1,save⟩)
  refine ⟨d,reach,congrArg (·+1) locB,?_,inB.trans inA,outB.trans outA,curB.trans curA,?_⟩
  · intro i hi
    by_cases same : i=dst
    · subst i; simpa [d,Config.assign] using logarithm
    · simpa [d,Config.assign,Function.update_of_ne same,memA] using otherB i hi
  · have aCap : a.written ⊆ c.written∪Finset.range 18 := by
      rw [show a.written=_ from wrA]; exact Finset.union_subset Finset.subset_union_left (small.trans Finset.subset_union_right)
    have bCap := wrB.trans (Finset.union_subset aCap ((Finset.range_mono (by decide : 5 ≤ 18)).trans Finset.subset_union_right))
    exact Finset.insert_subset_iff.mpr ⟨Finset.subset_union_right (Finset.mem_range.mpr fixed),bCap⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterLogs -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_logs_append (pre post : Program) :
    ParameterLogsAt (pre++parameterLogsCode pre.length++post) pre.length := by
  let Q := pre++parameterLogsCode pre.length++post
  have get (i : ℕ) (hi : i < 57) : Q[pre.length+i]?=(parameterLogsCode pre.length)[i]? :=
    inline_append pre (parameterLogsCode pre.length) post i hi
  change ParameterLogsAt Q pre.length
  refine ⟨⟨?_,?_,get 10 (by decide)⟩,⟨?_,?_,get 24 (by decide)⟩,
    ⟨?_,?_,get 36 (by decide)⟩,⟨?_,?_,get 49 (by decide)⟩,?_⟩
  · intro j hj
    change j < 1 at hj
    rw [get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 9 at hj
    change Q[pre.length+1+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 4 at hj
    change Q[pre.length+11+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 9 at hj
    change Q[pre.length+15+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 2 at hj
    change Q[pre.length+25+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 9 at hj
    change Q[pre.length+27+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 3 at hj
    change Q[pre.length+37+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 9 at hj
    change Q[pre.length+40+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 7 at hj
    change Q[pre.length+50+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl

theorem run_parameter_logs {Q : Program} {entry w m σ : ℕ} (code : ParameterLogsAt Q entry)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (len : (c.mem 172).toNat=m) (alpha : (c.mem 171).toNat=σ) (lo : 2 ≤ m+σ)
    (sumFit : 4*(m+σ) < 2^w) (lengthFit : 4*(bigL σ m+1) < 2^w)
    (rawFit : 4*(σ+2) < 2^w) (hw : 0 < w) :
    ∃ e, Reach Q ω c e ∧ e.pc=entry+57 ∧ (e.mem 1).toNat=w ∧
      e.mem 9=BitVec.ofNat w (Nat.clog 2 (bigL σ m)) ∧
      e.mem 10=BitVec.ofNat w (expBits σ m) ∧ e.mem 14=BitVec.ofNat w (Nat.clog 2 (σ+2)) ∧
      (∀ i, 4 < i → i∉({9,10,12,14} : Finset ℕ) → e.mem i=c.mem i) ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧ e.written ⊆ c.written∪Finset.range 18 := by
  let L := bigL σ m
  let k := Nat.clog 2 (m+σ)
  have kpos : 0 < k := Nat.clog_pos (by decide) lo
  have lpos : 0 < L := by change 0 < 8*k; omega
  have argA : (regEval parameterSumOps c.mem 0).toNat=m+σ := by
    simp [parameterSumOps,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,len,alpha,
      Nat.mod_eq_of_lt (by omega : m+σ < 2^w)]
  obtain ⟨a,ca,pcA,vA,inA,outA,curA,wrA⟩ :=
    run_parameter_log code.first ω c pc argA (by omega) sumFit (by decide) (by decide)
  have aValue : a.mem 12=BitVec.ofNat w k := by simpa [k] using vA 12 (by decide)
  have aOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 12) : a.mem i=c.mem i := by
    simpa [parameterSumOps,regEval,Assignment.apply,Function.update_of_ne,hn,show i ≠ 0 by omega] using vA i hi
  have scale : regEval parameterLengthOps a.mem 12=BitVec.ofNat w L ∧
      regEval parameterLengthOps a.mem 0=BitVec.ofNat w L := by
    simp [parameterLengthOps,regEval,Assignment.apply,RegOp.eval,aValue,←BitVec.ofNat_add]
    change BitVec.ofNat w _=BitVec.ofNat w (8*k)
    congr 1 <;> omega
  have argB : (regEval parameterLengthOps a.mem 0).toNat=L := by
    rw [scale.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [L]; omega)]
  obtain ⟨b,ab,pcB,vB,inB,outB,curB,wrB⟩ :=
    run_parameter_log code.precision ω a pcA argB lpos (by dsimp [L]; omega) (by decide) (by decide)
  have bValue : b.mem 9=BitVec.ofNat w (Nat.clog 2 L) := by simpa using vB 9 (by decide)
  have bLength : b.mem 12=BitVec.ofNat w L := by simpa [scale.1] using vB 12 (by decide)
  have bOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 9) (ht : i ≠ 12) : b.mem i=a.mem i := by
    simpa [parameterLengthOps,regEval,Assignment.apply,Function.update_of_ne,hn,ht,show i ≠ 0 by omega] using vB i hi
  have one : 1 < 2^w := by omega
  have argC : (regEval parameterExponentOps b.mem 0).toNat=L+1 := by
    simp [parameterExponentOps,regEval,Assignment.apply,RegOp.eval,bLength,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [L]; omega : L+1 < 2^w)]
  obtain ⟨d,bd,pcD,vD,inD,outD,curD,wrD⟩ :=
    run_parameter_log code.exponent ω b pcB argC (by omega) lengthFit (by decide) (by decide)
  have dValue : d.mem 10=BitVec.ofNat w (expBits σ m) := by simpa [expBits,L] using vD 10 (by decide)
  have dOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 10) : d.mem i=b.mem i := by
    simpa [parameterExponentOps,regEval,Assignment.apply,Function.update_of_ne,hn,
      show i ≠ 2 by omega,show i ≠ 0 by omega] using vD i hi
  have alphabet : (d.mem 171).toNat=σ := by rw [dOther 171 (by decide) (by decide),
    bOther 171 (by decide) (by decide) (by decide),aOther 171 (by decide) (by decide),alpha]
  have alphabetWord : d.mem 171=BitVec.ofNat w σ := by rw [←alphabet,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have argR : (regEval parameterAlphabetOps d.mem 0).toNat=σ+2 := by
    simp [parameterAlphabetOps,regEval,Assignment.apply,RegOp.eval,alphabetWord,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : σ+2 < 2^w)]
  obtain ⟨r,dr,pcR,vR,inR,outR,curR,wrR⟩ :=
    run_parameter_log code.alphabet ω d pcD argR (by omega) rawFit (by decide) (by decide)
  have rValue : r.mem 14=BitVec.ofNat w (Nat.clog 2 (σ+2)) := by simpa using vR 14 (by decide)
  have rOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 14) : r.mem i=d.mem i := by
    simpa [parameterAlphabetOps,regEval,Assignment.apply,Function.update_of_ne,hn,
      show i ≠ 2 by omega,show i ≠ 0 by omega] using vR i hi
  obtain ⟨e,re,pcE,word,inE,outE,curE,vE,wrE⟩ := inline_header_word_width code.width ω r pcR hw
  refine ⟨e,ca.trans (ab.trans (bd.trans (dr.trans re))),pcE,word,?_,?_,?_,?_,
    inE.trans (inR.trans (inD.trans (inB.trans inA))),outE.trans (outR.trans (outD.trans (outB.trans outA))),
    curE.trans (curR.trans (curD.trans (curB.trans curA))),?_⟩
  · rw [vE 9 (by decide),rOther 9 (by decide) (by decide),dOther 9 (by decide) (by decide)]; exact bValue
  · rw [vE 10 (by decide),rOther 10 (by decide) (by decide)]; exact dValue
  · rw [vE 14 (by decide)]; exact rValue
  · intro i hi hs
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs
    rw [vE i (by omega),rOther i hi hs.2.2.2,dOther i hi hs.2.1,bOther i hi hs.1 hs.2.2.1,aOther i hi hs.2.2.1]
  · let R := c.written∪Finset.range 18
    have low : Finset.range 18 ⊆ R := Finset.subset_union_right
    have cb := wrB.trans (Finset.union_subset wrA low)
    have cd := wrD.trans (Finset.union_subset cb low)
    have cr := wrR.trans (Finset.union_subset cd low)
    exact wrE.trans (Finset.union_subset cr ((Finset.range_mono (by decide : 3 ≤ 18)).trans low))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterPlacement -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

private theorem lemma92SeedParameterPlacement_counter_precision (m σ : ℕ) (pos : 0 < bigL σ m) :
    kCnt σ m=Nat.clog 2 (bigL σ m)+2 := by
  have twice (a : ℕ) (ha : 0 < a) : Nat.clog 2 (2*a)=Nat.clog 2 a+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2 ≤ 2*a)]
    rw [show (2*a+2-1)/2=a by omega]
  change Nat.clog 2 (4*bigL σ m)=_
  rw [show 4*bigL σ m=2*(2*bigL σ m) by omega,twice _ (by omega),twice _ pos]

theorem parameter_operand_image {w m σ primeCell : ℕ} (μ : ℕ→BitVec w)
    (apart : 8 ≠ primeCell) (pos : 0 < bigL σ m)
    (precision : μ 9=BitVec.ofNat w (Nat.clog 2 (bigL σ m)))
    (exponent : μ 10=BitVec.ofNat w (expBits σ m)) :
    let ν := regEval (parameterOperands primeCell) μ
    ν 8=μ 1 ∧ ν 1=μ primeCell ∧ ν 13=μ 172 ∧ ν 14=μ 14 ∧
      ν 4=BitVec.ofNat w (bCnt σ m) ∧ ν 9=BitVec.ofNat w (hashQ (hashB σ m)) ∧
      ν 15=BitVec.ofNat w (hashB σ m) ∧ ν 6=μ 6 ∧ ν 7=μ 7 := by
  let k := Nat.clog 2 (bigL σ m)
  have b : bCnt σ m=k+1+1+1+expBits σ m := by rw [bCnt,lemma92SeedParameterPlacement_counter_precision _ _ pos]
  have q : hashQ (hashB σ m)=k+k+(k+k)+(k+k+(k+k)) := by change 16*k/2=_; omega
  have hash : hashB σ m=(k+k+(k+k)+(k+k+(k+k)))+(k+k+(k+k)+(k+k+(k+k))) := by change 16*k=_; omega
  have prec : μ 9=BitVec.ofNat w k := precision
  simp [parameterOperands,regEval,Assignment.apply,RegOp.eval,Ne.symm apart,
    prec,exponent,←BitVec.ofNat_add,b,hash]
  congr 1
  unfold hashQ
  omega

theorem parameter_count_image {w m σ : ℕ} (μ : ℕ→BitVec w)
    (mreg : μ 13=BitVec.ofNat w m) (raw : μ 14=BitVec.ofNat w (Nat.clog 2 (σ+2)))
    (hash : μ 15=BitVec.ofNat w (hashB σ m)) (counter : μ 4=BitVec.ofNat w (bCnt σ m))
    (width : μ 8=BitVec.ofNat w w) (qreg : μ 9=BitVec.ofNat w (hashQ (hashB σ m)))
    (blockFit : blockLen σ m < 2^w) (doubleFit : 2*hashQ (hashB σ m) ≤ w) :
    let ν := regEval parameterCounts μ
    (ν 5).toNat=blockLen σ m ∧ (ν 9).toNat=w/(2*hashQ (hashB σ m)) ∧
      (∀ i, i ∉ ({2,5,9,17} : Finset ℕ) → ν i=μ i) := by
  let q := hashQ (hashB σ m)
  have payload : (m+1+1+1)*(Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+1+1)=blockLen σ m := rfl
  have small : q+q < 2^w := lt_of_le_of_lt (by dsimp [q]; omega) Nat.lt_two_pow_self
  refine ⟨?_,?_,?_⟩
  · simp [parameterCounts,regEval,Assignment.apply,RegOp.eval,mreg,raw,hash,counter,
      ←BitVec.ofNat_add,BitVec.ofNat_mul_ofNat,payload,BitVec.toNat_ofNat,Nat.mod_eq_of_lt blockFit]
  · have qword : μ 9=BitVec.ofNat w q := qreg
    simp [parameterCounts,regEval,Assignment.apply,RegOp.eval,qword,width,←BitVec.ofNat_add,
      BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt Nat.lt_two_pow_self,two_mul,q]
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [parameterCounts,regEval,Assignment.apply,Function.update_of_ne,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterMachine -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_append (pre post : Program) (primeCell : ℕ) :
    ParameterAt (pre++parameterCode pre.length primeCell++post) pre.length primeCell := by
  let tail := (parameterOperands primeCell).map Assignment.instr ++ parameterCounts.map Assignment.instr ++ post
  have get := inline_append pre (parameterCode pre.length primeCell) post
  refine ⟨?_,?_,?_⟩
  · simpa only [parameterCode,tail,List.append_assoc] using parameter_logs_append pre tail
  · intro j hj
    rw [Nat.add_assoc,get _ (by change 57+j < 80; omega)]
    interval_cases j <;> rfl
  · intro j hj
    rw [Nat.add_assoc,get _ (by change 69+j < 80; omega)]
    interval_cases j <;> rfl

theorem run_parameters {Q : Program} {entry w m σ primeCell : ℕ} (code : ParameterAt Q entry primeCell)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (len : (c.mem 172).toNat=m) (alpha : (c.mem 171).toNat=σ) (lo : 2 ≤ m+σ)
    (pcell : 18 ≤ primeCell) (prime : (c.mem primeCell).toNat=hashPrime (hashB σ m))
    (sumFit : 4*(m+σ) < 2^w) (lengthFit : 4*(bigL σ m+1) < 2^w)
    (rawFit : 4*(σ+2) < 2^w) (hw : 0 < w) (blockFit : blockLen σ m < 2^w)
    (doubleFit : 2*hashQ (hashB σ m) ≤ w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+80 ∧ (d.mem 1).toNat=hashPrime (hashB σ m) ∧
      (d.mem 5).toNat=blockLen σ m ∧ (d.mem 9).toNat=w/(2*hashQ (hashB σ m)) ∧
      d.mem 6=c.mem 6 ∧ d.mem 7=c.mem 7 ∧ (∀ i,17 < i → d.mem i=c.mem i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      d.written ⊆ c.written∪Finset.range 18 := by
  obtain ⟨a,ca,locA,width,k,e,raw,otherA,insA,outsA,curA,wrA⟩ :=
    run_parameter_logs code.logs ω c pc len alpha lo sumFit lengthFit rawFit hw
  let b := run Q ω a 12
  have ac : ∀ j < (parameterOperands primeCell).length,Q[a.pc+j]?=(parameterOperands primeCell)[j]?.map Assignment.instr :=
    locA.symm ▸ code.operands
  obtain ⟨locB,memB,insB,outsB,curB,wrB⟩ := reg_circuit Q ω (parameterOperands primeCell) a ac
  change b.mem=regEval (parameterOperands primeCell) a.mem at memB
  have bLoc : b.pc=entry+69 := by change b.pc=a.pc+12 at locB; rw [locB,locA]
  have positive : 0 < bigL σ m := by
    have h := Nat.clog_pos (by decide : 1 < 2) lo
    change 0 < 8*Nat.clog 2 (m+σ)
    omega
  obtain ⟨wreg,ph,mreg,rreg,creg,qreg,hreg,kreg,ptr⟩ :=
    parameter_operand_image a.mem (by omega : 8 ≠ primeCell) positive k e
  rw [←memB] at wreg ph mreg rreg creg qreg hreg kreg ptr
  have mword : b.mem 13=BitVec.ofNat w m := by
    rw [mreg,otherA 172 (by decide) (by decide),←len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have wword : b.mem 8=BitVec.ofNat w w := calc
    _ = BitVec.ofNat w (a.mem 1).toNat := by simpa using wreg
    _ = _ := congrArg (BitVec.ofNat w) width
  have dc : ∀ j < parameterCounts.length,Q[b.pc+j]?=parameterCounts[j]?.map Assignment.instr :=
    bLoc.symm ▸ code.counts
  let d := run Q ω b 11
  obtain ⟨locD,memD,insD,outsD,curD,wrD⟩ := reg_circuit Q ω parameterCounts b dc
  change d.mem=regEval parameterCounts b.mem at memD
  obtain ⟨row,group,frame⟩ := parameter_count_image b.mem mword (rreg.trans raw) hreg creg wword qreg blockFit doubleFit
  rw [←memD] at row group frame
  have removed (i : ℕ) (hi : 17 < i) : d.mem i=c.mem i := by
    rw [frame i (by simp; omega),memB]
    have same := otherA i (by omega) (by simp; omega)
    simpa (disch := omega) [parameterOperands,regEval,Assignment.apply,Function.update_of_ne] using same
  have keepPrime : a.mem primeCell=c.mem primeCell := otherA primeCell (by omega) (by simp; omega)
  have dprime : (d.mem 1).toNat=hashPrime (hashB σ m) := by rw [frame 1 (by decide),ph,keepPrime,prime]
  have dloc : d.pc=entry+80 := by change d.pc=b.pc+11 at locD; rw [locD,bLoc]
  refine ⟨d,ca.trans ((show Reach Q ω a b from ⟨12,rfl⟩).trans ⟨11,rfl⟩),dloc,dprime,row,group,
    (frame 6 (by decide)).trans (kreg.trans (otherA 6 (by decide) (by decide))),
    (frame 7 (by decide)).trans (ptr.trans (otherA 7 (by decide) (by decide))),removed,
    insD.trans (insB.trans insA),outsD.trans (outsB.trans outsA),curD.trans (curB.trans curA),?_⟩
  let R := c.written∪Finset.range 18
  have low : Finset.range 18 ⊆ R := Finset.subset_union_right
  have smallB : regCells (parameterOperands primeCell) ⊆ Finset.range 18 := by
    change regCells (parameterOperands 0) ⊆ Finset.range 18
    decide
  have bCap : b.written ⊆ R := by
    change b.written=a.written∪regCells (parameterOperands primeCell) at wrB
    rw [wrB]; exact Finset.union_subset wrA (smallB.trans low)
  change d.written=b.written∪regCells parameterCounts at wrD
  rw [wrD]; exact Finset.union_subset bCap ((by decide : regCells parameterCounts ⊆ Finset.range 18).trans low)

end ExactPatternStream.ImplementationProof.SeedRow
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

/- Stage.HashPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem hash_prime_boot_append (pre post : Program) (lenReg sigmaReg : ℕ) :
    HashPrimeBootAt (pre ++ hashPrimeBootCode pre.length lenReg sigmaReg ++ post)
      pre.length lenReg sigmaReg := by
  have fetch := inline_append pre (hashPrimeBootCode pre.length lenReg sigmaReg) post
  refine ⟨fetch 0 (by change 0 < 42; decide),?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 1+j < 42; omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 3 at hj
    rw [Nat.add_assoc,fetch _ (by change 10+j < 42; omega)]
    interval_cases j <;> rfl
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 13+j < 42; omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 7 at hj
    rw [Nat.add_assoc,fetch _ (by change 22+j < 42; omega)]
    interval_cases j <;> rfl
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 29+j < 42; omega)]
    interval_cases j <;> rfl

theorem hash_prime_boot {w entry lenReg sigmaReg : ℕ} {Q : Program}
    (code : HashPrimeBootAt Q entry lenReg sigmaReg) (ω : Tape w) (c : Config w)
    (pc : c.pc=entry) (m σ : ℕ) (len : (c.mem lenReg).toNat=m)
    (alph : (c.mem sigmaReg).toNat=σ) (lo : 2 ≤ m+σ)
    (sumFit : 4*(m+σ) < 2^w) (primeFit : 2*hashPrime (hashB σ m) < 2^w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+42 ∧ (d.mem 3).toNat=hashPrime (hashB σ m) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 5 < i → d.mem i=c.mem i) ∧ d.written ⊆ c.written∪Finset.range 6 := by
  let k := Nat.clog 2 (bigL σ m)
  obtain ⟨lpos,kpos,lfit,powerFit,width⟩ := hash_threshold_fits m σ w lo primeFit
  let a := c.assign 0 (c.mem lenReg+c.mem sigmaReg)
  have first : step Q ω c=a := by rw [step,pc,code.add]
  have aval : (a.mem 0).toNat=m+σ := by
    simp [a,Config.assign,BitVec.toNat_add,len,alph,Nat.mod_eq_of_lt (by omega : m+σ < 2^w)]
  obtain ⟨b,ab,locB,_,countB,inB,outB,curB,wrB,keepB⟩ :=
    inline_clog code.logSum ω a (by simp [a,Config.assign,pc]) aval (by omega) sumFit
  let x := run Q ω b 3
  have xc : ∀ i < hashLengthOps.length,Q[b.pc+i]?=hashLengthOps[i]?.map Assignment.instr :=
    locB.symm ▸ code.scale
  obtain ⟨locX,memX,inX,outX,curX,wrX⟩ := reg_circuit Q ω hashLengthOps b xc
  change x.mem=regEval hashLengthOps b.mem at memX
  have xloc : x.pc=entry+13 := by change x.pc=b.pc+3 at locX; rw [locX,locB]
  have xval : (x.mem 0).toNat=bigL σ m := by
    rw [memX,hash_length_register _ _ _ countB,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨y,xy,locY,coverY,_,inY,outY,curY,wrY,keepY⟩ :=
    inline_clog code.logLength ω x xloc xval (by omega) lfit
  let z := run Q ω y 7
  have zc : ∀ i < hashTrialOps.length,Q[y.pc+i]?=hashTrialOps[i]?.map Assignment.instr :=
    locY.symm ▸ code.trial
  obtain ⟨locZ,memZ,inZ,outZ,curZ,wrZ⟩ := reg_circuit Q ω hashTrialOps y zc
  change z.mem=regEval hashTrialOps y.mem at memZ
  have zloc : z.pc=entry+29 := by change z.pc=y.pc+7 at locZ; rw [locZ,locY]
  let T := 2^(8*k-1)
  have zval : (z.mem 1).toNat=T-1 := by rw [memZ]; exact hash_trial_register _ kpos powerFit coverY
  let p := hashPrime (hashB σ m)
  have lower : T ≤ p := by
    change 2^(8*k-1) ≤ p
    rw [←width]
    exact (Nat.find_spec (Nat.exists_infinite_primes (2^(hashQ (hashB σ m)-1)))).1
  have nonzero : 2 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k] at *; omega : 1 ≤ 8*k-1)
  have minimal (j : ℕ) (hj : T-1 < j) (lt : j < p) : ¬j.Prime := by
    intro prime
    apply (Nat.find_min (Nat.exists_infinite_primes (2^(hashQ (hashB σ m)-1))) lt)
    refine ⟨?_,prime⟩
    rw [width]
    change T ≤ j
    omega
  obtain ⟨t,locD,found,trace⟩ := PrimeSearch.inline_least_prime code.prime ω z zloc zval
    (by omega) (by omega) (hashPrime_prime _) minimal primeFit
  let d := run Q ω z t
  obtain ⟨wrD,inD,outD,curD,keepD⟩ := trace t le_rfl
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨1,first⟩).trans
    (ab.trans ((show Reach Q ω b x from ⟨3,rfl⟩).trans (xy.trans
      ((show Reach Q ω y z from ⟨7,rfl⟩).trans ⟨t,rfl⟩))))
  refine ⟨d,reach,locD,found,inD.trans (inZ.trans (inY.trans (inX.trans inB))),
    outD.trans (outZ.trans (outY.trans (outX.trans outB))),
    curD.trans (curZ.trans (curY.trans (curX.trans curB))),?_,?_⟩
  · intro i hi
    have zkeep : z.mem i=y.mem i := by
      rw [memZ]
      simp [hashTrialOps,regEval,Assignment.apply,Function.update_of_ne,
        show i ≠ 1 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega]
    have xkeep : x.mem i=b.mem i := by
      rw [memX]
      simp [hashLengthOps,regEval,Assignment.apply,Function.update_of_ne,show i ≠ 0 by omega]
    exact (keepD i (by simp; omega)).trans (zkeep.trans ((keepY i (by omega)).trans (xkeep.trans
      ((keepB i (by omega)).trans (Function.update_of_ne (by omega : i ≠ 0) _ _)))))
  · let R := c.written∪Finset.range 6
    have low : Finset.range 6 ⊆ R := Finset.subset_union_right
    have cap5 : Finset.range 5 ⊆ R := (Finset.range_mono (by decide : 5 ≤ 6)).trans low
    have aCap : a.written ⊆ R := Finset.insert_subset_iff.mpr ⟨low (by decide),Finset.subset_union_left⟩
    have bCap := wrB.trans (Finset.union_subset aCap cap5)
    have xCap : x.written ⊆ R := by
      change x.written=b.written∪regCells hashLengthOps at wrX
      rw [wrX]; exact Finset.union_subset bCap ((by decide : regCells hashLengthOps ⊆ Finset.range 6).trans low)
    have yCap := wrY.trans (Finset.union_subset xCap cap5)
    have zCap : z.written ⊆ R := by
      change z.written=y.written∪regCells hashTrialOps at wrZ
      rw [wrZ]; exact Finset.union_subset yCap ((by decide : regCells hashTrialOps ⊆ Finset.range 6).trans low)
    exact wrD.trans (Finset.union_subset zCap ((by decide : ({2,3,4,5} : Finset ℕ) ⊆ Finset.range 6).trans low))

end ExactPatternStream.ImplementationProof
end

/- Stage.HashPrimeBootFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem hash_prime_call_append (pre post : Program) (lenReg sigmaReg bank dst : ℕ) :
    HashPrimeCallAt (pre ++ hashPrimeCallCode pre.length lenReg sigmaReg bank dst ++ post)
      pre.length lenReg sigmaReg bank dst := by
  let saved := (copyBank 0 bank 6).map Assignment.instr
  let tail := [.bor dst 3 3] ++ (copyBank bank 0 6).map Assignment.instr ++ post
  have before : (pre++saved).length=pre.length+6 := by simp [saved]
  have fetch := inline_append pre (hashPrimeCallCode pre.length lenReg sigmaReg bank dst) post
  refine ⟨?_,?_,fetch 48 (by change 48 < 55; decide),?_⟩
  · intro j hj
    rw [fetch _ (by change j < 55; omega)]
    interval_cases j <;> rfl
  · simpa only [before,saved,tail,hashPrimeCallCode,List.append_assoc] using
      hash_prime_boot_append (pre++saved) tail lenReg sigmaReg
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 49+j < 55; omega)]
    interval_cases j <;> rfl

theorem hash_prime_call {w entry lenReg sigmaReg bank dst : ℕ} {Q : Program}
    (code : HashPrimeCallAt Q entry lenReg sigmaReg bank dst) (ω : Tape w) (c : Config w)
    (pc : c.pc=entry) (m σ : ℕ) (len : (c.mem lenReg).toNat=m)
    (alph : (c.mem sigmaReg).toNat=σ) (lo : 2 ≤ m+σ)
    (sumFit : 4*(m+σ) < 2^w) (primeFit : 2*hashPrime (hashB σ m) < 2^w)
    (safeBank : 6 ≤ bank) (safeDst : 6 ≤ dst)
    (lenOutside : lenReg < bank ∨ bank+6 ≤ lenReg)
    (alphaOutside : sigmaReg < bank ∨ bank+6 ≤ sigmaReg)
    (dstOutside : dst < bank ∨ bank+6 ≤ dst) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+55 ∧ (d.mem dst).toNat=hashPrime (hashB σ m) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i,i ≠ dst → (i < bank ∨ bank+6 ≤ i) → d.mem i=c.mem i) ∧
      ∀ j ≤ t,∀ i∈(run Q ω c j).written,
        i∈c.written ∨ i < 6 ∨ bank ≤ i ∧ i < bank+6 ∨ i=dst := by
  let a := run Q ω c 6
  have save : ∀ j < 6,Q[c.pc+j]?=(copyBank 0 bank 6)[j]?.map Assignment.instr := pc.symm ▸ code.save
  obtain ⟨locA,snapshot,otherA,inA,outA,curA,wrA⟩ :=
    copy_register_bank (src:=0) (dst:=bank) (n:=6) ω c (Or.inl (by omega)) save
  have aLen : (a.mem lenReg).toNat=m := (congrArg (fun z : BitVec w => z.toNat) (otherA lenReg lenOutside)).trans len
  have aAlpha : (a.mem sigmaReg).toNat=σ :=
    (congrArg (fun z : BitVec w => z.toNat) (otherA sigmaReg alphaOutside)).trans alph
  obtain ⟨b,ab,locB,value,inB,outB,curB,otherB,wrB⟩ :=
    hash_prime_boot code.compute ω a (locA.trans (congrArg (·+6) pc)) m σ aLen aAlpha lo sumFit primeFit
  let u := b.assign dst (b.mem 3)
  have store : step Q ω b=u := by rw [step,locB,code.publish]; simp [u]
  let d := run Q ω u 6
  have restore : ∀ j < 6,Q[u.pc+j]?=(copyBank bank 0 6)[j]?.map Assignment.instr := by
    have uloc : u.pc=entry+49 := by change b.pc+1=_; rw [locB]
    exact uloc.symm ▸ code.restore
  obtain ⟨locD,copy,otherD,inD,outD,curD,wrD⟩ :=
    copy_register_bank (src:=bank) (dst:=0) (n:=6) ω u (Or.inr (by omega)) restore
  have reached : Reach Q ω c d := (show Reach Q ω c a from ⟨6,rfl⟩).trans
    (ab.trans ((show Reach Q ω b u from ⟨1,store⟩).trans ⟨6,rfl⟩))
  obtain ⟨t,exec⟩ := reached
  have dloc : d.pc=entry+55 := by change d.pc=u.pc+6 at locD; rw [locD]; change b.pc+1+6=_; rw [locB]
  have published : (d.mem dst).toNat=hashPrime (hashB σ m) := by
    have pass : d.mem dst=u.mem dst := otherD dst (Or.inr (by omega))
    rw [pass]
    simpa [u,Config.assign] using value
  have endWrites (i : ℕ) (h : i∈d.written) :
      i∈c.written ∨ i < 6 ∨ bank ≤ i ∧ i < bank+6 ∨ i=dst := by
    rcases (wrD i).mp h with hu|low
    · change i∈insert dst b.written at hu
      rcases Finset.mem_insert.mp hu with eq|hb
      · exact Or.inr (Or.inr (Or.inr eq))
      · rcases Finset.mem_union.mp (wrB hb) with ha|scratch
        · rcases (wrA i).mp ha with hc|backup
          · exact Or.inl hc
          · exact Or.inr (Or.inr (Or.inl backup))
        · exact Or.inr (Or.inl (Finset.mem_range.mp scratch))
    · exact Or.inr (Or.inl (by omega))
  refine ⟨t,?_⟩
  dsimp only
  rw [exec]
  refine ⟨dloc,published,inD.trans (inB.trans inA),outD.trans (outB.trans outA),
    curD.trans (curB.trans curA),?_,?_⟩
  · intro i ne outside
    by_cases low : i < 6
    · have fromBank : d.mem i=u.mem (bank+i) := by simpa only [Nat.zero_add] using copy i low
      have ukeep : u.mem (bank+i)=b.mem (bank+i) := Function.update_of_ne (by omega : bank+i ≠ dst) _ _
      have orig : a.mem (bank+i)=c.mem i := by simpa only [Nat.zero_add] using snapshot i low
      exact fromBank.trans (ukeep.trans ((otherB _ (by omega)).trans orig))
    · have du : d.mem i=u.mem i := otherD i (Or.inr (by omega))
      have ub : u.mem i=b.mem i := Function.update_of_ne ne _ _
      exact du.trans (ub.trans ((otherB i (by omega)).trans (otherA i outside)))
  · intro j hj i h
    exact endWrites i (exec ▸ PackedRAM.run_written_mono Q ω c hj h)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPatternHashField -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem first_pattern_hash_field {w σ : ℕ} (P T : List (Fin σ)) (post : Program)
    (bank dst : ℕ) (bankHigh : 174 ≤ bank) (dstHigh : bank+6 ≤ dst)
    (ω : Tape w) (nonempty : 0 < P.length) (nFit : T.length < 2^w)
    (residualFit : 2*(residualPrime T.length P.length σ : ℕ) < 2^w)
    (hashFit : 2*hashPrime (hashB σ P.length) < 2^w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (fits : p ≤ 2^w),
      TapeDraw.readWord (fieldWord p w fits) ω = some (x,used) →
      let Q := firstPatternBootCode ++ [.read 18] ++
        (.sub 0 18 8 :: (hashPrimeCallCode 54 172 171 bank dst ++ post))
      ∃ d,streamState Q P T ω 0=some d ∧
        let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
        ∃ t,let f := run Q ω e t
          f.pc=109 ∧ (f.mem dst).toNat=hashPrime (hashB σ P.length) ∧ f.input=[] ∧
          f.output=[] ∧ f.coinPos=used ∧ (f.mem 0).toNat=(P[0]'nonempty).val ∧
          (f.mem 16).toNat=x.val ∧ (f.mem 17).toNat=p ∧
          (f.mem 170).toNat=T.length ∧ (f.mem 171).toNat=σ ∧ (f.mem 172).toNat=P.length ∧
          (∀ i < 174,f.mem i=e.mem i) ∧
          ∀ j ≤ t,(run Q ω e j).written ⊆ Finset.range 174 ∪ Finset.Ico bank (bank+6) ∪ {dst} := by
  intro p x used fits read Q
  let hashBlock := hashPrimeCallCode 54 172 171 bank dst
  obtain ⟨d,done,h⟩ := first_pattern_label P T (hashBlock++post) ω nonempty nFit residualFit x used fits read
  let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
  obtain ⟨pc,input,output,coin,label,_,seed,modulus,high,alphabet,len,_,_,charged⟩ := h
  have code : HashPrimeCallAt Q 54 172 171 bank dst := by
    let pre : Program := firstPatternBootCode ++ [.read 18,.sub 0 18 8]
    have length : pre.length=54 := rfl
    simpa only [length,pre,Q,List.append_assoc,List.cons_append,List.nil_append] using
      hash_prime_call_append pre post 172 171 bank dst
  have nontrivial : 2 ≤ P.length+σ := by
    have := (P[0]'nonempty).isLt
    omega
  have sumFit := (residual_boot_operands P.length σ T.length).trans_lt residualFit
  obtain ⟨t,pcF,pub,inF,outF,curF,frame,foot⟩ :=
    hash_prime_call code ω e pc P.length σ len alphabet nontrivial sumFit hashFit
      (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr dstHigh)
  let f := run Q ω e t
  have keep (i : ℕ) (hi : i < 174) : f.mem i=e.mem i := frame i (by omega) (Or.inl (by omega))
  have val (i : ℕ) (hi : i < 174) : (f.mem i).toNat=(e.mem i).toNat :=
    congrArg (fun z : BitVec w => z.toNat) (keep i hi)
  refine ⟨d,done,t,pcF,pub,inF.trans input,outF.trans output,curF.trans coin,
    (val 0 (by decide)).trans label,(val 16 (by decide)).trans seed,(val 17 (by decide)).trans modulus,
    (val 170 (by decide)).trans high,(val 171 (by decide)).trans alphabet,
    (val 172 (by decide)).trans len,keep,?_⟩
  intro j hj i hi
  rcases foot j hj i hi with old|low|backup|published
  · exact Finset.subset_union_left (Finset.subset_union_left (charged old))
  · exact Finset.subset_union_left (Finset.subset_union_left (Finset.mem_range.mpr (by omega)))
  · exact Finset.subset_union_left (Finset.subset_union_right (Finset.mem_Ico.mpr backup))
  · exact Finset.subset_union_right (Finset.mem_singleton.mpr published)

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedParameterCache -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_cache_append (pre post : Program) (bank base : ℕ) :
    ParameterCacheAt (pre++parameterCacheCode pre.length bank base++post) pre.length bank base := by
  let saved := (copyBank 0 bank 18).map Assignment.instr
  let body := parameterCode (pre.length+18) base
  let writes := (storeParameterOps base).map Assignment.instr
  let restored := (copyBank bank 0 18).map Assignment.instr
  let tail := writes ++ restored ++ post
  have before : (pre++saved).length=pre.length+18 := by simp [saved]
  have bodyLen : body.length=80 := rfl
  have writeLen : writes.length=2 := rfl
  have untilStore : (pre++saved++body).length=pre.length+98 := by rw [List.length_append,before,bodyLen]
  have untilRestore : (pre++saved++body++writes).length=pre.length+100 := by rw [List.length_append,untilStore,writeLen]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    have h := inline_append pre saved (body++tail) j (by simpa [saved] using hj)
    simpa only [saved,body,tail,writes,restored,parameterCacheCode,List.append_assoc,List.getElem?_map] using h
  · simpa only [before,saved,tail,writes,restored,parameterCacheCode,List.append_assoc] using parameter_append (pre++saved) tail base
  · intro j hj
    have h := inline_append (pre++saved++body) writes (restored++post) j (writeLen.symm ▸ hj)
    rw [untilStore] at h
    simpa only [saved,body,writes,restored,parameterCacheCode,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h := inline_append (pre++saved++body++writes) restored post j (by simpa [restored] using hj)
    rw [untilRestore] at h
    simpa only [saved,body,writes,restored,parameterCacheCode,List.append_assoc,List.getElem?_map] using h

theorem cache_parameters {Q : Program} {entry w m σ bank base : ℕ} (code : ParameterCacheAt Q entry bank base)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (bankHigh : 174 ≤ bank) (baseHigh : bank+18 ≤ base)
    (len : (c.mem 172).toNat=m) (alpha : (c.mem 171).toNat=σ) (lo : 2 ≤ m+σ)
    (prime : (c.mem base).toNat=hashPrime (hashB σ m))
    (sumFit : 4*(m+σ) < 2^w) (lengthFit : 4*(bigL σ m+1) < 2^w)
    (rawFit : 4*(σ+2) < 2^w) (hw : 0 < w) (blockFit : blockLen σ m < 2^w)
    (doubleFit : 2*hashQ (hashB σ m) ≤ w) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+118 ∧ (d.mem base).toNat=hashPrime (hashB σ m) ∧ (d.mem (base+1)).toNat=blockLen σ m ∧
      (d.mem (base+2)).toNat=w/(2*hashQ (hashB σ m)) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ (∀ i, i ≠ base+1 → i ≠ base+2 → (i < bank ∨ bank+18 ≤ i) → d.mem i=c.mem i) ∧
      ∀ j ≤ t,∀ i∈(run Q ω c j).written,
        i∈c.written ∨ i < 18 ∨ bank ≤ i ∧ i < bank+18 ∨ i=base+1 ∨ i=base+2 := by
  let a := run Q ω c 18
  obtain ⟨locA,snap,otherA,inA,outA,curA,wrA⟩ :=
    copy_register_bank (src:=0) (dst:=bank) (n:=18) ω c (Or.inl (by omega)) (pc.symm ▸ code.save)
  have kept (i : ℕ) (h : i < bank ∨ bank+18 ≤ i) : (a.mem i).toNat=(c.mem i).toNat :=
    congrArg (fun z : BitVec w => z.toNat) (otherA i h)
  obtain ⟨b,ab,locB,_,nRow,nGroup,_,_,otherB,inB,outB,curB,wrB⟩ :=
    run_parameters code.calculate ω a (locA.trans (congrArg (·+18) pc))
      ((kept 172 (Or.inl (by omega))).trans len) ((kept 171 (Or.inl (by omega))).trans alpha)
      lo (by omega) ((kept base (Or.inr baseHigh)).trans prime) sumFit lengthFit rawFit hw blockFit doubleFit
  let r := run Q ω b 2
  have site : ∀ j < (storeParameterOps base).length,Q[b.pc+j]?=(storeParameterOps base)[j]?.map Assignment.instr :=
    locB.symm ▸ code.store
  obtain ⟨locR,memR,inR,outR,curR,wrR⟩ := reg_circuit Q ω (storeParameterOps base) b site
  change r.mem=regEval (storeParameterOps base) b.mem at memR
  have row : r.mem (base+1)=b.mem 5 := by rw [memR]; simp [storeParameterOps,regEval,Assignment.apply,RegOp.eval]
  have group : r.mem (base+2)=b.mem 9 := by
    rw [memR]
    simp [storeParameterOps,regEval,Assignment.apply,RegOp.eval,show 9 ≠ base+1 by omega]
  have rOther (i : ℕ) (one : i ≠ base+1) (two : i ≠ base+2) : r.mem i=b.mem i := by
    rw [memR]; simp [storeParameterOps,regEval,Assignment.apply,Function.update_of_ne,one,two]
  have rloc : r.pc=entry+100 := by change r.pc=b.pc+2 at locR; rw [locR,locB]
  let d := run Q ω r 18
  obtain ⟨locD,copy,otherD,inD,outD,curD,wrD⟩ :=
    copy_register_bank (src:=bank) (dst:=0) (n:=18) ω r (Or.inr (by omega)) (rloc.symm ▸ code.restore)
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨18,rfl⟩).trans
    (ab.trans ((show Reach Q ω b r from ⟨2,rfl⟩).trans ⟨18,rfl⟩))
  obtain ⟨t,exec⟩ := reach
  have frame (i : ℕ) (one : i ≠ base+1) (two : i ≠ base+2) (outside : i < bank ∨ bank+18 ≤ i) :
      d.mem i=c.mem i := by
    by_cases low : i < 18
    · have fromBank : d.mem i=r.mem (bank+i) := by simpa only [Nat.zero_add] using copy i low
      have original : a.mem (bank+i)=c.mem i := by simpa only [Nat.zero_add] using snap i low
      exact fromBank.trans ((rOther _ (by omega) (by omega)).trans ((otherB _ (by omega)).trans original))
    · exact (otherD i (Or.inr (by omega))).trans ((rOther i one two).trans ((otherB i (by omega)).trans (otherA i outside)))
  have drow : d.mem (base+1)=b.mem 5 := (otherD _ (Or.inr (by omega))).trans row
  have dgroup : d.mem (base+2)=b.mem 9 := (otherD _ (Or.inr (by omega))).trans group
  have dprime : (d.mem base).toNat=hashPrime (hashB σ m) := by rw [frame base (by omega) (by omega) (Or.inr baseHigh),prime]
  have endWrites (i : ℕ) (h : i∈d.written) :
      i∈c.written ∨ i < 18 ∨ bank ≤ i ∧ i < bank+18 ∨ i=base+1 ∨ i=base+2 := by
    rcases (wrD i).mp h with hr|low
    · change r.written=b.written∪regCells (storeParameterOps base) at wrR
      rw [wrR,Finset.mem_union] at hr
      rcases hr with hb|num
      · rcases Finset.mem_union.mp (wrB hb) with ha|small
        · rcases (wrA i).mp ha with hc|backup
          · exact Or.inl hc
          · exact Or.inr (Or.inr (Or.inl backup))
        · exact Or.inr (Or.inl (Finset.mem_range.mp small))
      · exact Or.inr (Or.inr (Or.inr (by simpa [regCells,storeParameterOps] using num)))
    · exact Or.inr (Or.inl (by omega))
  refine ⟨t,?_⟩
  dsimp only
  rw [exec]
  refine ⟨locD.trans (congrArg (·+18) rloc),dprime,(congrArg (fun z : BitVec w => z.toNat) drow).trans nRow,
    (congrArg (fun z : BitVec w => z.toNat) dgroup).trans nGroup,
    inD.trans (inR.trans (inB.trans inA)),outD.trans (outR.trans (outB.trans outA)),
    curD.trans (curR.trans (curB.trans curA)),frame,?_⟩
  intro j hj i hi
  exact endWrites i (exec ▸ PackedRAM.run_written_mono Q ω c hj hi)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstPatternRowCache -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem first_pattern_row_cache {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank base : ℕ) (bankHigh : 174 ≤ bank) (baseHigh : bank+18 ≤ base)
    (hm : 0 < P.length) (hmn : P.length ≤ T.length) (hn : 3 ≤ T.length) (alph : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (fits : p ≤ 2^w),TapeDraw.readWord (fieldWord p w fits) ω=some (x,used) →
      let Q := firstPatternBootCode ++ [.read 18] ++ (.sub 0 18 8 ::
        (hashPrimeCallCode 54 172 171 bank base ++ (parameterCacheCode 109 bank base ++ post)))
      ∃ d,streamState Q P T ω 0=some d ∧
        let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
        ∃ t,let f := run Q ω e t
          f.pc=227 ∧ f.input=[] ∧ f.output=[] ∧ f.coinPos=used ∧ (f.mem 0).toNat=(P[0]'hm).val ∧
          (f.mem 16).toNat=x.val ∧ (f.mem 17).toNat=p ∧
          (f.mem base).toNat=hashPrime (hashB σ P.length) ∧ (f.mem (base+1)).toNat=blockLen σ P.length ∧
          (f.mem (base+2)).toNat=w/(2*hashQ (hashB σ P.length)) ∧
          (∀ i < 174,f.mem i=e.mem i) ∧
          ∀ j ≤ t,(run Q ω e j).written ⊆
            Finset.range 174 ∪ Finset.Ico bank (bank+18) ∪ {base,base+1,base+2} := by
  intro p x used fits read Q
  have hσ : 1 ≤ σ := by have := (P[0]'hm).isLt; omega
  obtain ⟨nFit,rCap,hCap,sFit,lFit,aFit,hw,bFit,_,qFit,_⟩ :=
    parameter_bounds hm hmn hn hσ alph wide
  let cache := parameterCacheCode 109 bank base
  obtain ⟨d,done,th,h⟩ :=
    first_pattern_hash_field P T (cache++post) bank base bankHigh (by omega) ω hm nFit rCap hCap x used fits read
  let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
  let z := run Q ω e th
  obtain ⟨locZ,prZ,inZ,outZ,curZ,label,seed,residue,_,alpha,len,lowZ,footZ⟩ := h
  have code : ParameterCacheAt Q 109 bank base := by
    let pre := firstPatternBootCode ++ [.read 18] ++ (.sub 0 18 8 :: hashPrimeCallCode 54 172 171 bank base)
    have length : pre.length=109 := rfl
    have image := parameter_cache_append pre post bank base
    rw [length] at image
    simpa only [pre,Q,List.append_assoc,List.cons_append,List.nil_append] using image
  obtain ⟨tc,locF,prime,count,group,inF,outF,curF,keepF,footF⟩ :=
    cache_parameters code ω z locZ bankHigh baseHigh len alpha (by omega) prZ sFit lFit aFit hw (by omega) qFit.le
  let f := run Q ω z tc
  have low (i : ℕ) (hi : i < 174) : f.mem i=z.mem i := keepF i (by omega) (by omega) (Or.inl (by omega))
  have val (i : ℕ) (hi : i < 174) : (f.mem i).toNat=(z.mem i).toNat :=
    congrArg (fun a : BitVec w => a.toNat) (low i hi)
  let R := Finset.range 174 ∪ Finset.Ico bank (bank+18) ∪ {base,base+1,base+2}
  have bankMem {i : ℕ} (lo : bank ≤ i) (hi : i < bank+18) : i∈R :=
    Finset.subset_union_left (Finset.subset_union_right (Finset.mem_Ico.mpr ⟨lo,hi⟩))
  have cacheMem {i : ℕ} (v : i=base ∨ i=base+1 ∨ i=base+2) : i∈R :=
    Finset.subset_union_right (by simpa only [Finset.mem_insert,Finset.mem_singleton] using v)
  have small {i : ℕ} (hi : i < 174) : i∈R := Finset.subset_union_left (Finset.subset_union_left (Finset.mem_range.mpr hi))
  have firstFoot (j : ℕ) (hj : j ≤ th) : (run Q ω e j).written ⊆ R := by
    intro i hi
    rcases Finset.mem_union.mp (footZ j hj hi) with region|cell
    · rcases Finset.mem_union.mp region with fixed|bk
      · exact small (Finset.mem_range.mp fixed)
      · obtain ⟨a,b⟩ := Finset.mem_Ico.mp bk
        exact bankMem a (by omega)
    · exact cacheMem (Or.inl (Finset.mem_singleton.mp cell))
  refine ⟨d,done,th+tc,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨locF,inF.trans inZ,outF.trans outZ,curF.trans curZ,(val 0 (by decide)).trans label,
    (val 16 (by decide)).trans seed,(val 17 (by decide)).trans residue,prime,count,group,
    fun i hi => (low i hi).trans (lowZ i hi),?_⟩
  intro j hj
  by_cases early : j ≤ th
  · exact firstFoot j early
  · intro i hi
    rw [show j=th+(j-th) by omega,run_add] at hi
    rcases footF (j-th) (by omega) i hi with old|fixed|bk|h1|h2
    · exact firstFoot th le_rfl old
    · exact small (by omega)
    · exact bankMem bk.1 bk.2
    · exact cacheMem (Or.inr (Or.inl h1))
    · exact cacheMem (Or.inr (Or.inr h2))

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedEmptyCursor -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem install_empty_cursor {Q : Program} {w cache paused g : ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (split : cache+3 ≤ paused) (fits : 512 < 2^w)
    (size : (c.mem (cache+2)).toNat=g)
    (site : ∀ j < (emptyCursorOps cache paused).length,
      Q[c.pc+j]?=(emptyCursorOps cache paused)[j]?.map Assignment.instr) :
    let d := run Q ω c 8
    d.pc=c.pc+8 ∧ (d.mem (paused+7)).toNat=512 ∧ (d.mem (paused+8)).toNat=g ∧
      (d.mem (paused+10)).toNat=0 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ u, u ≠ paused+7 → u ≠ paused+8 → u ≠ paused+10 → d.mem u=c.mem u) ∧
      ∀ j ≤ 8,(run Q ω c j).written ⊆ c.written ∪ {paused+7,paused+8,paused+10} := by
  let d := run Q ω c 8
  obtain ⟨pc,mem,ins,outs,coins,writes⟩ := reg_circuit Q ω (emptyCursorOps cache paused) c site
  change d.mem=regEval (emptyCursorOps cache paused) c.mem at mem
  have ptr : d.mem (paused+7)=BitVec.ofNat w 512 := by
    rw [mem]
    simp (disch := omega) only [emptyCursorOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,
      Function.update_of_ne,Function.update_self,RegOp.eval]
    simp only [show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  have left : d.mem (paused+8)=c.mem (cache+2) := by
    rw [mem]
    simp (disch := omega) [emptyCursorOps,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne]
  have zero : d.mem (paused+10)=0 := by
    rw [mem]
    simp [emptyCursorOps,regEval,Assignment.apply,RegOp.eval]
  have keep (u : ℕ) (h7 : u ≠ paused+7) (h8 : u ≠ paused+8) (h10 : u ≠ paused+10) : d.mem u=c.mem u := by
    rw [mem]
    simp [emptyCursorOps,regEval,Assignment.apply,Function.update_of_ne,h7,h8,h10]
  have foot : d.written=c.written∪{paused+7,paused+8,paused+10} := by
    change d.written=c.written∪regCells (emptyCursorOps cache paused) at writes
    rw [writes]
    congr 1
    ext a
    simp [regCells,emptyCursorOps,or_comm,or_left_comm,or_assoc]
  dsimp only
  exact ⟨pc,by rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits],
    (congrArg BitVec.toNat left).trans size,by rw [zero]; rfl,ins,outs,coins,keep,
    fun j hj => (PackedRAM.run_written_mono Q ω c hj).trans foot.subset⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedFirstCursor -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem first_cursor_program_eq (bank cache paused : ℕ) (post : Program) :
    firstCursorPrefix bank cache paused++post=firstCursorProgram bank cache paused post := by
  simp only [firstCursorPrefix,firstCursorProgram,List.append_assoc,List.cons_append,List.nil_append]

private theorem lemma92SeedFirstCursor_first_cursor_site (bank cache paused : ℕ) (post : Program)
    (j : ℕ) (hj : j < (emptyCursorOps cache paused).length) :
    (firstCursorProgram bank cache paused post)[227+j]?=(emptyCursorOps cache paused)[j]?.map Assignment.instr := by
  let pre := firstPatternBootCode++[.read 18,.sub 0 18 8]++hashPrimeCallCode 54 172 171 bank cache++
    parameterCacheCode 109 bank cache
  have initial : firstPatternBootCode.length=52 := rfl
  have call : (hashPrimeCallCode 54 172 171 bank cache).length=55 := rfl
  have calcLen : (parameterCode (109+18) cache).length=80 := rfl
  have storeLen : (storeParameterOps cache).length=2 := rfl
  have len : pre.length=227 := by
    simp only [pre,List.length_append,initial,List.length_cons,List.length_nil,call,parameterCacheCode,
      List.length_map,copyBank_length,calcLen,storeLen]
  rw [←first_cursor_program_eq,←len]
  change (pre++(emptyCursorOps cache paused).map Assignment.instr++post)[pre.length+j]?=_
  rw [inline_append pre _ post j (by simpa only [List.length_map] using hj),List.getElem?_map]

attribute [local irreducible] DynBrooks.run

theorem first_cursor_from_public {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused : ℕ) (low : 174 ≤ bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : cache+3 ≤ paused) (reserved : paused+18 ≤ 512)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (rf : p ≤ 2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (x,used) →
    let Q := firstCursorProgram bank cache paused post
    let g := w/(2*hashQ (hashB σ P.length))
    ∃ d,streamState Q P T ω 0=some d ∧
      let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
      ∃ t,let f := run Q ω e t
        f.pc=235 ∧ f.input=[] ∧ f.output=[] ∧ f.coinPos=used ∧
        (f.mem 0).toNat=(P[0]'hm).val ∧ (f.mem 16).toNat=x.val ∧ (f.mem 17).toNat=p ∧
        (f.mem cache).toNat=hashPrime (hashB σ P.length) ∧
        (f.mem (cache+1)).toNat=blockLen σ P.length ∧ (f.mem (cache+2)).toNat=g ∧
        (f.mem (paused+7)).toNat=512 ∧ (f.mem (paused+8)).toNat=g ∧ (f.mem (paused+10)).toNat=0 ∧
        (∀ i < 174,f.mem i=e.mem i) ∧ ∀ j ≤ t,(run Q ω e j).written ⊆ Finset.range 512 := by
  intro p x used rf draw Q g
  let init := (emptyCursorOps cache paused).map Assignment.instr
  obtain ⟨d,raw,t,loc,ins,outs,coin,label,val,preg,prime,count,group,learner,foot⟩ :=
    first_pattern_row_cache k P T (init++post) bank cache low cacheHigh hm lengths hn alphabet wide ω x used rf draw
  let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
  let a := run Q ω e t
  have site (j : ℕ) (hj : j < (emptyCursorOps cache paused).length) :
      Q[a.pc+j]?=(emptyCursorOps cache paused)[j]?.map Assignment.instr := by
    rw [show a.pc=227 from loc]
    exact lemma92SeedFirstCursor_first_cursor_site bank cache paused post j hj
  have exp : 10 ≤ w :=
    (show 10 ≤ 8*(64*(k+2)+2) by omega).trans <| (Nat.le_mul_of_pos_right _ (MainProof.ell_pos _)).trans wide
  have fits : 512 < 2^w := (show 512 < 2^10 by decide).trans_le (Nat.pow_le_pow_right (by decide) exp)
  obtain ⟨locB,ptr,left,zero,inB,outB,coinB,keep,footB⟩ := install_empty_cursor ω a pausedHigh fits group site
  let f := run Q ω a 8
  have lowMem (i : ℕ) (hi : i ≤ cache+2) : f.mem i=a.mem i := keep i (by omega) (by omega) (by omega)
  have natMem (i : ℕ) (hi : i ≤ cache+2) : (f.mem i).toNat=(a.mem i).toNat := congrArg BitVec.toNat (lowMem i hi)
  have area : Finset.range 174 ∪ Finset.Ico bank (bank+18) ∪ {cache,cache+1,cache+2} ⊆ Finset.range 512 := by
    intro i mem
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at mem ⊢
    omega
  have cursor : ({paused+7,paused+8,paused+10}:Finset ℕ) ⊆ Finset.range 512 := by
    intro i mem
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at mem ⊢
    omega
  have final : f.written ⊆ Finset.range 512 := (footB 8 le_rfl).trans (Finset.union_subset ((foot t le_rfl).trans area) cursor)
  refine ⟨d,raw,t+8,?_⟩
  dsimp only
  rw [run_add]
  exact ⟨locB.trans (congrArg (·+8) loc),inB.trans ins,outB.trans outs,coinB.trans coin,
    (natMem 0 (by omega)).trans label,(natMem 16 (by omega)).trans val,(natMem 17 (by omega)).trans preg,
    (natMem _ (by omega)).trans prime,(natMem _ (by omega)).trans count,(natMem _ le_rfl).trans group,ptr,left,zero,
    fun i hi => (lowMem i (by omega)).trans (learner i hi),
    fun j hj => (PackedRAM.run_written_mono Q ω e hj).trans ((run_add Q ω e t 8) ▸ final)⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem solution {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused : ℕ) (low : 174 ≤ bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : cache+3 ≤ paused) (reserved : paused+18 ≤ 512)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (rf : p ≤ 2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (x,used) →
    let Q := firstCursorProgram bank cache paused post
    let g := w/(2*hashQ (hashB σ P.length))
    ∃ d,streamState Q P T ω 0=some d ∧
      let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
      ∃ t,let f := run Q ω e t
        f.pc=235 ∧ f.input=[] ∧ f.output=[] ∧ f.coinPos=used ∧
        (f.mem 0).toNat=(P[0]'hm).val ∧ (f.mem 16).toNat=x.val ∧ (f.mem 17).toNat=p ∧
        (f.mem cache).toNat=hashPrime (hashB σ P.length) ∧
        (f.mem (cache+1)).toNat=blockLen σ P.length ∧ (f.mem (cache+2)).toNat=g ∧
        (f.mem (paused+7)).toNat=512 ∧ (f.mem (paused+8)).toNat=g ∧ (f.mem (paused+10)).toNat=0 ∧
        (∀ i < 174,f.mem i=e.mem i) ∧ ∀ j ≤ t,(run Q ω e j).written ⊆ Finset.range 512 :=
  @ExactPatternStream.ImplementationProof.first_cursor_from_public σ w k P T post bank cache paused low cacheHigh pausedHigh reserved hm lengths hn alphabet wide ω
