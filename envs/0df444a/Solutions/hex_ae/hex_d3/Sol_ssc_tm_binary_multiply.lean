-- Prove2me | solution 1 for ssc_tm_binary_multiply
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:21.605769+00:00
-- url     : https://prove2.me/submissions/58d3f3a5-8153-4d22-aa26-0996f39a0a6a

import Theorems.hex_2c.hex_c5.Thm_ssc_tm_product_round
import Theorems.hex_e6.hex_de.Thm_ssc_tm_repeat
import Mathlib.Data.Nat.Log
private theorem codeBound (l : List Bool) : Ssc.bitsValue l<2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp [Ssc.bitsValue,pow_succ] at * <;> omega

theorem solution (rows : List Ssc.ProductRow) (L suffix : List Ssc.Symbol) (base : ℤ) :
    let n := rows.length
    let last := Nat.log 2 (Ssc.productY rows)
    let time := (last+1)*(9*n+3)+last
    ∃ (out : List Ssc.ProductRow) (lastBit : Bool),
      let finish := Ssc.productCfg 7 lastBit false false L (.sep::Ssc.productWord out++ .sep::suffix) base
      Ssc.Segment Ssc.multiplyMachine base (base+3*(n:ℤ)+1)
        (Ssc.productCfg 0 false false false L (.sep::Ssc.productWord rows++ .sep::suffix) base) time finish ∧
      Turing.TM0.step Ssc.multiplyMachine finish.1=none ∧ out.length=n ∧ Ssc.productY out=0 ∧
      Ssc.productA out=(Ssc.productA rows+Ssc.productX rows*Ssc.productY rows)%(2^n) ∧ time≤(n+1)*(9*n+4) := by
  let n := rows.length
  let last := Nat.log 2 (Ssc.productY rows)
  let word (i : ℕ) := (fun xs : List Ssc.ProductRow => (Ssc.productPass xs).1)^[i] rows
  let pass (i : ℕ) := Ssc.productPass (word i)
  have next (i : ℕ) : word (i+1)=(pass i).1 := Function.iterate_succ_apply' _ _ _
  have prop (i : ℕ) := ssc_tm_product_round (word i) L suffix base
  have lengths (i : ℕ) : (word i).length=n := by
    induction i with
    | zero => rfl
    | succ i ih => exact ((congrArg List.length (next i)).trans (prop i).2.2.1).trans ih
  have halves (i : ℕ) : Ssc.productY (word i)=Ssc.productY rows/2^i := by
    induction i with
    | zero => simp [word]
    | succ i ih =>
      rw [next,(prop i).2.2.2.1,ih,Nat.div_div_eq_div_mul,pow_succ]
  have invariant (i : ℕ) : (Ssc.productA (word i)+Ssc.productX (word i)*Ssc.productY (word i))%(2^n)=
      (Ssc.productA rows+Ssc.productX rows*Ssc.productY rows)%(2^n) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [next]
      have preservation := (prop i).2.2.2.2.2
      rw [lengths] at preservation
      exact preservation.trans ih
  let ready (i : ℕ) := Ssc.productCfg 0 false false false L (.sep::Ssc.productWord (word i)++ .sep::suffix) base
  let finish (i : ℕ) := Ssc.productCfg 7 (pass i).2.1 (pass i).2.2 false L (.sep::Ssc.productWord (pass i).1++ .sep::suffix) base
  have flag (i : ℕ) : (pass i).2.2=true ↔ i<last := by
    rw [(prop i).2.2.2.2.1,←next,halves]
    by_cases zero : Ssc.productY rows=0
    · simp [last,zero]
    · have inc : 0<Ssc.productY rows/2^(i+1) ↔ 2^(i+1)≤Ssc.productY rows := by
        rw [Nat.div_pos_iff]
        simp
      exact inc.trans (Nat.le_log_iff_pow_le (by decide : 1<2) zero).symm
  have again (i : ℕ) : Ssc.productAgain (finish i).1.q=decide (i<last) := by
    change Ssc.productAgain (Ssc.productLabel 7 (pass i).2.1 (pass i).2.2 false)=_
    simp only [Ssc.productAgain,Ssc.productLabel,Equiv.symm_apply_apply]
    apply Bool.eq_iff_iff.mpr
    simpa using flag i
  have repeated := ssc_tm_repeat Ssc.productRoundMachine Ssc.productAgain last base (base+3*(n:ℤ)+1)
    ready finish (fun _ => 9*n+3) (fun i _ => by simpa only [lengths] using (prop i).1)
    (fun i _ => (prop i).2.1) (fun i _ => again i) (fun i _ => by
      change Ssc.productCfg 0 false false false L (.sep::Ssc.productWord (word (i+1))++ .sep::suffix) base=_
      rw [next]
      rfl)
  have total : (Finset.range (last+1)).sum (fun _ => 9*n+3)+last=(last+1)*(9*n+3)+last := by simp
  have stopped : (pass last).2.2=false := Bool.eq_false_iff.mpr (fun h => (Nat.lt_irrefl last) ((flag last).mp h))
  have done : Ssc.productY (word (last+1))=0 := by
    rw [next]
    have no := (prop last).2.2.2.2.1
    change (pass last).2.2=true ↔ 0<Ssc.productY (pass last).1 at no
    rw [stopped] at no
    exact Nat.eq_zero_of_not_pos (fun pos => Bool.noConfusion (no.mpr pos))
  have finalVal := invariant (last+1)
  rw [done,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by
    simpa [Ssc.productA,lengths] using codeBound ((word (last+1)).map (fun r => r.2.2)))] at finalVal
  have bound : last≤n := by
    by_cases z : Ssc.productY rows=0
    · simp [last,z]
    · apply Nat.le_of_lt
      apply (Nat.log_lt_iff_lt_pow (by decide : 1<2) z).mpr
      simpa [Ssc.productY,n] using codeBound (rows.map Prod.fst)
  have work : (last+1)*(9*n+3)+last≤(n+1)*(9*n+4) := by
    have inc := Nat.mul_le_mul_right (9*n+3) (Nat.succ_le_succ bound)
    rw [show (n+1)*(9*n+4)=(n+1)*(9*n+3)+(n+1) by ring]
    exact Nat.add_le_add inc (Nat.le_succ_of_le bound)
  dsimp only
  refine ⟨word (last+1),(pass last).2.1,?_,?_,lengths _,done,finalVal,work⟩
  · rw [total] at repeated
    simpa only [next,ready,finish,stopped,show word 0=rows from rfl,Ssc.multiplyMachine,n,last] using repeated.1
  · simpa only [next,finish,stopped,Ssc.multiplyMachine] using repeated.2
