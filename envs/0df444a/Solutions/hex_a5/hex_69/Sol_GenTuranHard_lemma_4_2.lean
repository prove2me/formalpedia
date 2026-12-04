-- Prove2me | solution 1 for GenTuranHard.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:23:00.799684+00:00
-- url     : https://prove2.me/submissions/b3fd757e-5e5b-43f4-9fbc-62bd869948ac

import Mathlib
import Definitions.hex_5f.hex_e3.Def_GenTuranHard_quotGraph


open GenTuranHard

namespace GenTuranHardAux42

lemma card_le (Q : FinGraph) (I : Finset (Fin Q.1)) : (quotGraph Q I).1 ≤ Q.1 := by
  classical
  show Fintype.card (QuotV Q I) ≤ Q.1
  unfold QuotV
  rw [Fintype.card_sum]
  have h1 : Fintype.card (Quotient (Relation.EqvGen.setoid (quotRel Q I)))
      ≤ Fintype.card {v : Fin Q.1 // v ∉ I} :=
    Fintype.card_le_of_surjective _ Quotient.mk_surjective
  have h2 : Fintype.card {v : Fin Q.1 // v ∈ I ∧ ∀ w, ¬ Q.2.Adj v w}
      ≤ Fintype.card {v : Fin Q.1 // v ∈ I} :=
    Fintype.card_le_of_injective (fun x => ⟨x.1, x.2.1⟩) (fun x y h => by
      simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
  have h3 : Fintype.card {v : Fin Q.1 // v ∉ I} + Fintype.card {v : Fin Q.1 // v ∈ I} = Q.1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {v : Fin Q.1 // v ∈ I} ≤ Q.1 := by
      simpa using Fintype.card_subtype_le (fun v : Fin Q.1 => v ∈ I)
    omega
  omega

lemma bip (Q : FinGraph) (I : Finset (Fin Q.1)) (hQ : Q.2.IsBipartite) :
    (quotGraph Q I).2.IsBipartite := by
  obtain ⟨c⟩ := hQ
  have hcl : ∀ a b : {v : Fin Q.1 // v ∉ I},
      Relation.EqvGen (quotRel Q I) a b → c a.1 = c b.1 := by
    intro a b h
    induction h with
    | rel x y hr =>
      obtain ⟨v, -, hx, hy⟩ := hr
      have h1 := c.valid hx
      have h2 := c.valid hy
      omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let f : Quotient (Relation.EqvGen.setoid (quotRel Q I)) → Fin 2 :=
    Quotient.lift (fun a => c a.1) (fun a b h => hcl a b h)
  let col : QuotV Q I → Fin 2
    | Sum.inl A => f A
    | Sum.inr _ => 0
  have C : (quotAdj Q I).Coloring (Fin 2) := by
    refine SimpleGraph.Coloring.mk col ?_
    intro X Y hXY
    match X, Y, hXY with
    | Sum.inl _, Sum.inl _, ⟨_, a, b, ha, hb, hab⟩ =>
      subst ha hb
      exact c.valid hab
    | Sum.inl _, Sum.inr _, h => exact h.elim
    | Sum.inr _, _, h => exact h.elim
  show ((quotAdj Q I).comap (Fintype.equivFin (QuotV Q I)).symm).Colorable 2
  exact ⟨SimpleGraph.Coloring.mk (fun x => C ((Fintype.equivFin (QuotV Q I)).symm x))
    (fun h => C.valid h)⟩

end GenTuranHardAux42

theorem solution (Q : FinGraph) (hQ : Q.2.IsBipartite) (I : Finset (Fin Q.1))
    (hI : Q.2.IsIndepSet (I : Set (Fin Q.1))) :
    (quotGraph Q I).1 ≤ Q.1 ∧ (quotGraph Q I).2.IsBipartite :=
  ⟨GenTuranHardAux42.card_le Q I, GenTuranHardAux42.bip Q I hQ⟩
