-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.integral_dual_preserved_by_integralMonoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:57:05.39778+00:00
-- url     : https://prove2.me/submissions/af91c7a6-3f2f-495e-a7d2-92bcafbb16f2

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Theorems.hex_39.hex_b7.Thm_Formalism_MainNotions_G_ColumnFamilies_dividedPower_dualOperators_apply
import Theorems.hex_68.hex_2c.Thm_Formalism_MainNotions_G_ColumnFamilies_binomialDual_apply_weightVector
import Theorems.hex_e8.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_mul
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_sum
import Theorems.hex_9d.hex_b8.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_negOnePow
import Theorems.hex_3b.hex_1f.Thm_Formalism_MainNotions_G_ColumnFamilies_stableLattice_weight_decomposition
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution [CharZero (KK O)] (E : GLOps n (KK O) V) (hE : (⨆ mu : Fin n → ℤ, weightSp E mu) = ⊤)
    (M : Submodule O V) (hM : UZStable (O := O) E M) {u' : Module.End (KK O) (Module.Dual (KK O) V)}
    (hu : u' ∈ UZmon (dualOps E)) :
    ∀ ψ : Module.Dual (KK O) V, (∀ x ∈ M, Oval O (ψ x)) → ∀ x ∈ M, Oval O (u' ψ x) := by
  unfold UZmon at hu
  induction hu using Submonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨a, b, k, hab, rfl⟩ | ⟨a, k, rfl⟩
    · intro ψ hψ x hx
      rw [dividedPower_dualOperators_apply]
      exact Oval.mul (Oval.negOnePow k) (hψ _ (hM _ (Or.inl ⟨a, b, k, hab, rfl⟩) x hx))
    · intro ψ hψ x hx
      obtain ⟨f, hfw, hfM, rfl⟩ := stableLattice_weight_decomposition E hE M hM hx
      rw [map_sum]
      exact Oval.sum _ _ fun nu _ => by
        rw [binomialDual_apply_weightVector E a k ψ (hfw nu)]
        exact Oval.mul (Oval.int _) (hψ _ (hfM nu))
  | one =>
    intro ψ hψ x hx
    exact hψ x hx
  | mul u v _ _ ihu ihv =>
    intro ψ hψ x hx
    exact ihu (v ψ) (ihv ψ hψ) x hx
end Formalism.MainNotions.G.ColumnFamilies
