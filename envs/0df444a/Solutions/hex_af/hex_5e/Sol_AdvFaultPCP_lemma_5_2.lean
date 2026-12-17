-- Prove2me | solution 1 for AdvFaultPCP.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:06:49.842906+00:00
-- url     : https://prove2.me/submissions/a396aa2e-0ce9-451c-8c7b-4f940c4ae5fc

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits

set_option autoImplicit false

open AdvFaultPCP

theorem solution {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] (ι : Fr →+* Fq)
    (a : Fr) :
    (∀ x : Fin 0 → Fr, (Gate.init : Gate Fq).f (fun l => ι (x l)) =
      fun k => ι ((Gate.init : Gate Fr).f x k)) ∧
    (∀ x : Fin 1 → Fr, (Gate.term : Gate Fq).f (fun l => ι (x l)) =
      fun k => ι ((Gate.term : Gate Fr).f x k)) ∧
    (∀ x : Fin 1 → Fr, (Gate.X (ι a)).f (fun l => ι (x l)) = fun k => ι ((Gate.X a).f x k)) ∧
    (∀ x : Fin 2 → Fr, (Gate.CX (ι a)).f (fun l => ι (x l)) = fun k => ι ((Gate.CX a).f x k)) ∧
    (∀ x : Fin 3 → Fr, (Gate.CCX (ι a)).f (fun l => ι (x l)) =
      fun k => ι ((Gate.CCX a).f x k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    funext k
    simp [Gate.init]
  · intro x
    funext k
    exact Fin.elim0 k
  · intro x
    funext k
    simp [Gate.X]
  · intro x
    funext k
    fin_cases k <;> simp [Gate.CX]
  · intro x
    funext k
    fin_cases k <;> simp [Gate.CCX]
