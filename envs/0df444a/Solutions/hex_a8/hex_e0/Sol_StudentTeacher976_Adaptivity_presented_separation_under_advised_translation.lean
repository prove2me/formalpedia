-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.presented_separation_under_advised_translation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:56:19.69303+00:00
-- url     : https://prove2.me/submissions/c3310f71-3dc4-4bd1-90e2-91ecd5c469f3

import Theorems.hex_65.hex_91.Thm_StudentTeacher976_Adaptivity_presented_adaptivity_separation_with_advice
import Theorems.hex_d5.hex_ac.Thm_StudentTeacher976_Adaptivity_advice_refutation_translation_transfer
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem solution (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R),
      (∃ g : Student, UniformStudent i g ∧
        StudentShape P (fun m => r m+1) (fun _ => 1) g ∧
        StudentWins P (fun m => r m+1) (fun _ => 1) g) ∧
      ∀ Q : RefutablePresentation i R,
        (∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g) →
        ¬ ∃ ψ : Word → Word → Word → Word,
          (∃ F : Word → Word, InFPAdvice i F ∧
            ∀ x y z, F (tup [x,y,z]) = ψ x y z) ∧
          (∀ x y z : Word, z.length=P.refutationLength.eval x.length →
            (ψ x y z).length=Q.refutationLength.eval x.length) ∧
          ∀ x y z : Word, z.length=P.refutationLength.eval x.length →
            Q.test x y (ψ x y z) → P.test x y z := by
  obtain ⟨R,P,hupper,hlower⟩ := presented_adaptivity_separation_with_advice i hardness r q hr hq
  refine ⟨R,P,hupper,?_⟩
  rintro Q ⟨g,hg,hs,hw⟩ ⟨ψ,heff,hlen,htest⟩
  exact hlower (advice_refutation_translation_transfer P Q r q hq.1 ψ heff hlen htest g hg hs hw)
