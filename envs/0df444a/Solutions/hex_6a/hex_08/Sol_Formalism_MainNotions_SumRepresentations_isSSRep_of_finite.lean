-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.isSSRep_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:47:34.44281+00:00
-- url     : https://prove2.me/submissions/f73352a1-199d-4b5f-adfc-b276aa6ca65f

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType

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
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution [CharZero k] (ρ : Γ →* GL (Fin a) k) (hfin : (Set.range ρ).Finite) :
    IsSSRep ρ := by
  intro W hW
  have hF : Finite ρ.range := by
    have h1 : ((ρ.range : Subgroup (GL (Fin a) k)) : Set (GL (Fin a) k)) = Set.range ρ := MonoidHom.coe_range ρ
    have h2 : ((ρ.range : Subgroup (GL (Fin a) k)) : Set (GL (Fin a) k)).Finite := h1 ▸ hfin
    exact h2.to_subtype
  have hN : NeZero ((Nat.card ρ.range : ℕ) : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have hss : Representation.IsSemisimpleRepresentation (glRep ρ.range.subtype) := inferInstance
  obtain ⟨W', hW'⟩ := hss.exists_isCompl ⟨W, by
    rintro ⟨_, γ, rfl⟩ v hv
    exact hW γ v hv⟩
  refine ⟨W'.toSubmodule, fun γ v hv => W'.apply_mem_toSubmodule ⟨ρ γ, γ, rfl⟩ hv, ?_, ?_⟩
  · rw [disjoint_iff]
    exact congrArg Subrepresentation.toSubmodule hW'.inf_eq_bot
  · rw [codisjoint_iff]
    exact congrArg Subrepresentation.toSubmodule hW'.sup_eq_top
end Formalism.MainNotions.SumRepresentations
