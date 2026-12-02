-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.two_round_games_can_have_advice_hard_honest_refutation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:21:22.740293+00:00
-- url     : https://prove2.me/submissions/cd49f026-4b46-4ed9-a0ef-84337e86f2ab

import Theorems.hex_31.hex_62.Thm_StudentTeacher976_Adaptivity_two_round_games_can_have_advice_hard_answer_pools
import Theorems.hex_d5.hex_2a.Thm_StudentTeacher976_Adaptivity_advised_honest_refuter_decides_relation

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TeacherHardnessViaAnswerPools
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem obstruction (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ∀ P : RefutablePresentation i R,
        ¬∃ F : Word→Word,InFPAdvice i F ∧ ∀ x y,
          (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
          (P.test x y (F (tup [x,y])) → R x y) := by
  obtain ⟨R,hupper,hgraph,hpool⟩ := two_round_games_can_have_advice_hard_answer_pools i hardness
  refine ⟨R,hupper,hgraph,?_⟩
  intro P
  rintro ⟨F,hF,hFs⟩
  apply hgraph
  exact advised_honest_refuter_decides_relation i P (fun x y => F (tup [x,y]))
    ⟨F,hF,fun _ _ => rfl⟩ (fun x y => (hFs x y).1) (fun x y => (hFs x y).2)
end StudentTeacher976.Adaptivity.TeacherHardnessViaAnswerPools
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ∀ P : RefutablePresentation i R,
        ¬∃ F : Word→Word,InFPAdvice i F ∧ ∀ x y,
          (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
          (P.test x y (F (tup [x,y])) → R x y) := TeacherHardnessViaAnswerPools.obstruction i hardness
end
