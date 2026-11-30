-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.unbounded_full_fixed_teacher_executions_outside_polynomial_exceptions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:52:39.367952+00:00
-- url     : https://prove2.me/submissions/b9a6af2c-bb9d-466d-ac90-f95d63248715

import Mathlib
import Theorems.hex_a3.hex_db.Thm_StudentTeacher976_Adaptivity_polynomial_packing_of_full_fixed_teacher_executions
import Theorems.hex_44.hex_16.Thm_StudentTeacher976_Adaptivity_polynomial_conversion_fixed_points

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TeacherRunPackingCombinatorics
theorem pairwise_disjoint_hit_card {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (B : Finset α)
    (hd : (F : Set (Finset α)).PairwiseDisjoint id)
    (hhit : ∀V∈F,(V∩B).Nonempty) : F.card≤B.card := by
  classical
  let g : F→B := fun V=>⟨Classical.choose (hhit V V.property),
    (Finset.mem_inter.mp (Classical.choose_spec (hhit V V.property))).2⟩
  have hg : Function.Injective g := by
    intro V T he
    apply Subtype.ext
    by_contra hne
    have hdis := hd V.property T.property hne
    have hVm : (g V).val∈V.val := (Finset.mem_inter.mp (Classical.choose_spec (hhit V V.property))).1
    have hTm : (g T).val∈T.val := (Finset.mem_inter.mp (Classical.choose_spec (hhit T T.property))).1
    have heval := congrArg Subtype.val he
    exact (Finset.disjoint_left.mp hdis) hVm (by rw [heval];exact hTm)
  exact Finset.card_le_card_of_injective (f:=g) hg

end StudentTeacher976.Adaptivity.TeacherRunPackingCombinatorics
end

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
  obtain ⟨L,W,hL,hpack⟩ := polynomial_packing_of_full_fixed_teacher_executions i hardness r hr
  refine ⟨L,W,hL,?_⟩
  intro q hq f hf hs B p hB N
  have hshape : ∀n : ℕ,0<n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f := by
    intro n hn
    obtain ⟨hk,hkd,he⟩ := hκ n hn
    have her : κ n=resource r (n*κ n) := by
      simpa only [resource,Nat.max_eq_right (show 1≤n*κ n by nlinarith)] using he
    exact hs n (κ n) hn hk her
  by_contra hno
  obtain ⟨n,F,hn,hN,hdisj,hF,hlarge⟩ := hpack κ d hκ q hq f hf hshape (p+1) N
  have hhit : ∀V∈F,(V∩(B n).toFinset).Nonempty := by
    intro V hVF
    by_contra hint
    have hav : ∀a∈V,a∈positiveInputs W n ∧ a∉B n := by
      intro a ha
      refine ⟨(hF V hVF).1 a ha,?_⟩
      intro hm
      exact hint ⟨a,Finset.mem_inter.mpr ⟨ha,List.mem_toFinset.mpr hm⟩⟩
    exact hno ⟨n,κ n,V,hn,hN,(hκ n hn).1,(hκ n hn).2.2,hav,(hF V hVF).2.1,(hF V hVF).2.2⟩
  have hcount := TeacherRunPackingCombinatorics.pairwise_disjoint_hit_card F (B n).toFinset hdisj hhit
  have hcountB := List.toFinset_card_le (B n)
  have hb := hB n
  have hbig : p.eval n+1≤F.card := by simpa using hlarge
  omega
end
