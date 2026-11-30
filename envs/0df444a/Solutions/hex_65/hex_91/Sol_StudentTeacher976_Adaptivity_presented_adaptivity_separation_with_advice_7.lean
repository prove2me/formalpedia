-- Prove2me | solution 7 for StudentTeacher976.Adaptivity.presented_adaptivity_separation_with_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:51:57.866153+00:00
-- url     : https://prove2.me/submissions/fb6cb7f4-a467-48fb-9a5e-efdef034103a

import Theorems.hex_39.hex_03.Thm_StudentTeacher976_Adaptivity_canonical_adaptivity_separation_all_parallel_budgets
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem solution (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R),
      (∃ g : Student,UniformStudent i g ∧
        StudentShape P (fun m => r m+1) (fun _ => 1) g ∧
        StudentWins P (fun m => r m+1) (fun _ => 1) g) ∧
      ¬∃ g : Student,
        (∃ F : Word → Word,InFPAdvice i F ∧ ∀ (x : Word) (t : ℕ) (H : List (List Word)),
          F (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H)) ∧
        StudentShape P r q g ∧ StudentWins P r q g  := by
  obtain ⟨R,P,hupper,hlower⟩ := canonical_adaptivity_separation_all_parallel_budgets i hardness r hr
  exact ⟨R,P,hupper,hlower q hq⟩
