-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.unbounded_full_fixed_teacher_executions_outside_polynomial_exceptions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:42:56.355311+00:00
-- url     : https://prove2.me/submissions/749391c9-add5-4b6c-9273-1aef9fec6dae

import Theorems.hex_f5.hex_fe.Thm_StudentTeacher976_Adaptivity_full_teacher_executions_along_selected_fixed_points
import Theorems.hex_44.hex_16.Thm_StudentTeacher976_Adaptivity_polynomial_conversion_fixed_points

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        TupleStudentShape W n k (resource q (n*k)) f) →
      ∀(B : ℕ→List Word)(p : Polynomial ℕ),(∀n,(B n).length≤p.eval n) →
      ∀N : ℕ,∃(n k : ℕ)(V : Finset Word),
        0<n ∧ N≤n ∧ 0<k ∧ k=r (n*k) ∧
        (∀a∈V,a∈positiveInputs W n ∧ a∉B n) ∧ V.card=k ∧
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length=k := by
  classical
  obtain ⟨ε,hε,hbound⟩ := hr.2.2.2
  obtain ⟨d,hd⟩ := polynomial_conversion_fixed_points r hr.2.1 ε hε hbound
  let κ : ℕ→ℕ := fun n => if hn : 0<n then Classical.choose (hd n hn) else 1
  have hκ : ∀n : ℕ,0<n → 0<κ n ∧ κ n≤(n+1)^d ∧ κ n=r (n*κ n) := by
    intro n hn
    dsimp only [κ]
    rw [dif_pos hn]
    exact Classical.choose_spec (hd n hn)
  obtain ⟨L,W,hL,hbad⟩ := full_teacher_executions_along_selected_fixed_points i hardness r hr
  refine ⟨L,W,hL,?_⟩
  intro q hq f hf hs B p hB N
  have hshape : ∀n : ℕ,0<n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f := by
    intro n hn
    obtain ⟨hk,hkd,he⟩ := hκ n hn
    have her : κ n=resource r (n*κ n) := by
      simpa only [resource,Nat.max_eq_right (show 1≤n*κ n by nlinarith)] using he
    exact hs n (κ n) hn hk her
  obtain ⟨n,V,hn,hN,hV,hVk,hfull⟩ := hbad κ d hκ q hq f hf hshape B p hB N
  exact ⟨n,κ n,V,hn,hN,(hκ n hn).1,(hκ n hn).2.2,hV,hVk,hfull⟩
end
