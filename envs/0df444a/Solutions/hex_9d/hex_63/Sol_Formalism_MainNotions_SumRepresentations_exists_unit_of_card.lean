-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.exists_unit_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:26:49.957145+00:00
-- url     : https://prove2.me/submissions/9f965175-34e7-4aea-8911-4c7c7655c5f9

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_a5.hex_9f.Thm_Formalism_IrreducibleCountingLemmas_Z_phi15_is_unit_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (w : PlE H)
    (h15 : Nat.card ((Ine (F := H.E) (N.plOm.1 w)).map (N.chi i 1)) = 15) :
    ∃ γ' ∈ Ine (F := H.E) (N.plOm.1 w), IsUnit (chi1 N i γ' - 1) := by
  have : Finite ((Ine (F := H.E) (N.plOm.1 w)).map (N.chi i 1)) :=
    Nat.finite_of_card_ne_zero (by rw [h15]; norm_num)
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (Ine (F := H.E) (N.plOm.1 w)).map (N.chi i 1))
  have ho : orderOf ζ = 15 := by rw [orderOf_eq_card_of_forall_mem_zpowers hζ, h15]
  have hp : IsPrimitiveRoot (((ζ : (N.O i)ˣ)) : N.O i) 15 := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.coe_submonoidClass_iff, ← ho]
    exact IsPrimitiveRoot.orderOf ζ
  obtain ⟨γ', hγ', he⟩ := ζ.2
  refine ⟨γ', hγ', ?_⟩
  have := Formalism.IrreducibleCountingLemmas.Z.phi15_is_unit_holds (N.O i) _ hp
  rw [← he] at this
  exact this
end Formalism.MainNotions.SumRepresentations
