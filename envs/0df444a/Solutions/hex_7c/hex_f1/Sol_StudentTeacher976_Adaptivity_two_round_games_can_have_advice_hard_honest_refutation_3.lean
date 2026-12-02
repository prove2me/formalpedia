-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.two_round_games_can_have_advice_hard_honest_refutation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:26:51.349766+00:00
-- url     : https://prove2.me/submissions/a45bf001-c953-449b-9970-d7ffaaf3977e

import Theorems.hex_92.hex_70.Thm_StudentTeacher976_Adaptivity_constant_answer_games_can_have_advice_hard_honest_refutation
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ∀ P : RefutablePresentation i R,
        ¬∃ F : Word→Word,InFPAdvice i F ∧ ∀ x y,
          (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
          (P.test x y (F (tup [x,y])) → R x y) := by
  obtain ⟨R,_hconstant,hgames,hgraph,hrefuters⟩ := constant_answer_games_can_have_advice_hard_honest_refutation i hardness
  exact ⟨R,hgames 2 (by omega),hgraph,hrefuters⟩
