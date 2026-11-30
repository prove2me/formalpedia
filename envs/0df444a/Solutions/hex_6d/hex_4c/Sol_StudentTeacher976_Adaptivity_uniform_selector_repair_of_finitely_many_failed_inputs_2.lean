-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.uniform_selector_repair_of_finitely_many_failed_inputs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:50:50.659487+00:00
-- url     : https://prove2.me/submissions/45014bd6-42f5-4873-b37e-59b837d99ba3

import Theorems.hex_d2.hex_65.Thm_StudentTeacher976_Adaptivity_uniform_selector_nonexistence_iff_unbounded_failure_lengths

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (htotal : ∀ x,∃ y,R x y)
    (f : Word → Word) (hf : InFP i f) (S : Finset Word)
    (hcorrect : ∀ x,x∉S → R x (f x)) :
    ∃ g : Word → Word,InFP i g ∧ ∀ x,R x (g x) := by
  classical
  by_contra hNo
  let N := S.sup (fun x : Word => x.length)+1
  obtain ⟨x,hpos,hlarge,hbad⟩ := (uniform_selector_nonexistence_iff_unbounded_failure_lengths
    i R htotal).mp hNo f hf N
  have houtside : x∉S := by
    intro hx
    have hb : x.length≤S.sup (fun w : Word => w.length) := Finset.le_sup hx
    dsimp [N] at hlarge
    omega
  exact hbad (hcorrect x houtside)
end
