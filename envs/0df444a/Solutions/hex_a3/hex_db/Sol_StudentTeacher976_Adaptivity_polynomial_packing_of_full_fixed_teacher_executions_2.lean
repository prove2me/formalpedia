-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.polynomial_packing_of_full_fixed_teacher_executions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:27:57.753925+00:00
-- url     : https://prove2.me/submissions/7c9e1322-dda3-4634-9c27-dcdad8dd57a5

import Theorems.hex_27.hex_d2.Thm_StudentTeacher976_Adaptivity_quantitative_disjoint_full_teacher_executions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped Classical
theorem solution (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(κ : ℕ→ℕ)(d : ℕ),
      (∀n : ℕ,0<n → 0<κ n ∧ κ n≤(n+1)^d ∧ κ n=r (n*κ n)) →
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n : ℕ,0<n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀(A : Polynomial ℕ)(N : ℕ),∃(n : ℕ)(F : Finset (Finset Word)),
        0<n ∧ N≤n ∧ (F : Set (Finset Word)).PairwiseDisjoint id ∧
        (∀V∈F,(∀a∈V,a∈positiveInputs W n) ∧ V.card=κ n ∧
          (fixedTrace W f (resource q (n*κ n)) (V.sort (·≤·)) (κ n)).length=κ n) ∧
        A.eval n≤F.card := by
  classical
  obtain ⟨L,W,hL,hpack⟩ := quantitative_disjoint_full_teacher_executions i hardness
  refine ⟨L,W,hL,?_⟩
  intro κ e hκ q hq f hf hs A N
  let P : Polynomial ℕ := 2*(Polynomial.X+1)^(2*e)*(A+1)+(Polynomial.X+1)^e
  let b := fun n => P.eval n
  have heval : ∀ n, b n = 2*(n+1)^(2*e)*(A.eval n+1)+(n+1)^e := by
    intro n
    simp only [b,P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  have hthreshold : ∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ P.eval n := by
    intro n hn
    refine ⟨?_,le_rfl⟩
    have hc := (Nat.sub_le (κ n) 1).trans (hκ n hn).2.1
    exact hc.trans (by rw [heval];omega)
  obtain ⟨n,U,F,hn,hN,hU,hbig,hdis,hRows,hcount⟩ := hpack κ e
    (fun n hn => ⟨(hκ n hn).1,(hκ n hn).2.1⟩) q hq f hf hs b P 0 hthreshold
    (fun _ => []) (by intro n;simp) N
  have hk : 0 < κ n := (hκ n hn).1
  have hpow : (κ n)^2 ≤ (n+1)^(2*e) := by
    have ht := Nat.pow_le_pow_left (hκ n hn).2.1 2
    simpa only [←pow_mul,Nat.mul_comm e 2] using ht
  have hnum : 2*(κ n)^2*A.eval n ≤ U.card := by
    calc
      _ ≤ 2*(n+1)^(2*e)*A.eval n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow)
      _ ≤ 2*(n+1)^(2*e)*(A.eval n+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ 2*(n+1)^(2*e)*(A.eval n+1)+(n+1)^e := Nat.le_add_right _ _
      _ = b n := (heval n).symm
      _ ≤ U.card := hbig.le
  have hden : 0 < 2*(κ n)^2 := by positivity
  have ha : A.eval n ≤ U.card/(2*(κ n)^2) := by
    apply (Nat.le_div_iff_mul_le hden).mpr
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hnum
  refine ⟨n,F,hn,hN,hdis,?_,ha.trans hcount⟩
  intro T hTF
  obtain ⟨hTU,hTk,hfull⟩ := hRows T hTF
  exact ⟨fun a ha => (hU a (hTU ha)).1,hTk,hfull⟩
end
