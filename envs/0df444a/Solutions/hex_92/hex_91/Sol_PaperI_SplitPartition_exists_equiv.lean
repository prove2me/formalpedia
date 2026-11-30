-- Prove2me | solution 1 for PaperI.SplitPartition.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:58:55.235247+00:00
-- url     : https://prove2.me/submissions/a73d4884-faf5-4e93-a9a3-d778236a1b39

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
namespace PaperI
namespace SplitPartition
theorem _root_.solution {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : SplitPartition G) :
    ∃ (p m : ℕ) (E : Fin p ⊕ Fin m ≃ V), (∀ i, E (Sum.inl i) ∈ P.clique) ∧
      ∀ a, E (Sum.inr a) ∈ P.independent := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card P.clique, Fintype.card P.independent,
    (((Fintype.equivFin P.clique).symm.sumCongr (Fintype.equivFin P.independent).symm).trans
      (Equiv.Set.union P.disjoint).symm).trans ((Equiv.subtypeEquivProp P.cover).trans
      (Equiv.Set.univ V)), fun i => ((Fintype.equivFin P.clique).symm i).2,
    fun a => ((Fintype.equivFin P.independent).symm a).2⟩
end SplitPartition
end PaperI
