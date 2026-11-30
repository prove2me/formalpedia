-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3sub_Bs_le_694d4373c2d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:16.193879+00:00
-- url     : https://prove2.me/submissions/58b79e75-d5da-4615-a8c5-71ff961e3cc4

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_b0.hex_1f.Thm_Formalism_MainNotions_BridgeLemma_sublattice_count_polynomial_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (M : LatticeW D)
    (hM : Module.Finite (𝓞 D.host.E) M ∧ Module.Projective (𝓞 D.host.E) M ∧ finrank (𝓞 D.host.E) M ≤ D.R.k)
    (j : ℕ) (hj : 1 ≤ j) : (((sublatticesAtLevel D M j).encard : ℕ∞) : ℝ≥0∞) ≤ levelWeight D j := by
  obtain ⟨h1, h2, h3⟩ := hM
  refine le_trans ?_ (Formalism.MainNotions.BridgeLemma.sublattice_count_polynomial_bound D M h3 j hj)
  have e : ENat.card {Q : Submodule (𝓞 D.host.E) M // Nat.card (M ⧸ Q) = j} =
      Set.encard {Q : Submodule (𝓞 D.host.E) M | Nat.card (M ⧸ Q) = j} := rfl
  rw [e]
  have : (sublatticesAtLevel D M j).encard ≤ Set.encard {Q : Submodule (𝓞 D.host.E) M | Nat.card (M ⧸ Q) = j} := by
    refine Set.encard_le_encard_of_injOn (f := fun M' => M'.comap M.subtype) ?_ ?_
    · intro M' hM'
      exact hM'.2
    · intro M₁ h₁ M₂ h₂ h
      have h' : Submodule.comap M.subtype M₁ = Submodule.comap M.subtype M₂ := h
      have a1 := Submodule.map_comap_subtype M M₁
      have a2 := Submodule.map_comap_subtype M M₂
      rw [h', a2, inf_eq_right.2 h₂.1, inf_eq_right.2 h₁.1] at a1
      exact a1.symm
  exact_mod_cast this
end Formalism.MainNotions.BridgeLemma₂
