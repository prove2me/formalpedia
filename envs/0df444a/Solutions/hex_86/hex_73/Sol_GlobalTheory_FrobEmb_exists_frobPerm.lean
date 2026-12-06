-- Prove2me | solution 1 for GlobalTheory.FrobEmb.exists_frobPerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:27:22.822409+00:00
-- url     : https://prove2.me/submissions/50751a1d-668a-41f6-9add-b755e0da5315

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_0b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithFrobeniusEmbeddingPermCmConj
import Theorems.hex_ba.hex_6d.Thm_GlobalTheory_FrobEmb_norm_le_one_of_isIntegral
import Theorems.hex_81.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isFrob
import Theorems.hex_fe.hex_14.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_base_field
import Theorems.hex_1b.hex_1e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_residue_cardinality_base_field
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.FrobEmb
namespace GlobalTheory.FrobEmb
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) [Fact l.Prime], ¬ (l : ℤ) ∣ NumberField.discr E →
    ∃ σ : Equiv.Perm (E →+* PadicAlgCl l), IsFrobPerm σ ∧ ∀ τ, σ (cj τ) = cj (σ τ) := by
  intro E _ _ _ l _ _
  obtain ⟨Fr, hFr⟩ := ReciprocityTheory.DiscreteGroups.LocalClassField.exists_isFrob (p := l) (K := ReciprocityTheory.DiscreteGroups.LocalClassField.Q0 l) ReciprocityTheory.DiscreteGroups.LocalClassField.finiteDimensional_base_field
  refine ⟨compPerm Fr.toRingEquiv, ?_, fun τ => rfl⟩
  intro τ x
  have hx : ‖τ (x : E)‖ ≤ 1 := norm_le_one_of_isIntegral (map_isIntegral_int τ x.isIntegral_coe)
  have h := hFr (τ (x : E)) hx
  rw [ReciprocityTheory.DiscreteGroups.LocalClassField.residue_cardinality_base_field] at h
  exact h
end GlobalTheory.FrobEmb
