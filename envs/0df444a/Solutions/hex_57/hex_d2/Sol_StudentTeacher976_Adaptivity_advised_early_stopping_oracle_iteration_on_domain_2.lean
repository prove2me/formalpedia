-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.advised_early_stopping_oracle_iteration_on_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:29:18.752879+00:00
-- url     : https://prove2.me/submissions/c98b5f8a-e619-4bfa-9c72-1897650f8b1d

import Theorems.hex_5d.hex_3a.Thm_StudentTeacher976_Adaptivity_advised_early_stopping_with_prefix_orbit_bounds

set_option autoImplicit false

section
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (F C : Word → Word)
    (hF : InFPAdvice i F) (hC : InFPAdvice i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    ∃ G : Word → Word, InFPAdvice i G ∧ ∀ x∈D,
      G x=S^[(prep x).1] (prep x).2 ∧ ∃ j≤(prep x).1,
        G x=F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by
  exact advised_early_stopping_with_prefix_orbit_bounds i F C hF hC prep hp B D
    (fun x hx j hj _ => horbit x hx j hj)
end
