-- Prove2me | solution 1 for GlobalTheory.T.classSum_regroup_finerLevel_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:38.397488+00:00
-- url     : https://prove2.me/submissions/9cc33c9b-4430-44f1-8d48-58c0e85dfcf6

import Mathlib
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumRegroupFinerLevelCosets
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_64.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumRegroupFinerLevelCosetsStatement
import Theorems.hex_17.hex_91.Thm_GlobalTheory_ClassRefineBridge_sum_isReps_refine
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G), Function.Injective ι → ∀ {J J₀ : Subgroup G}, J₀ ≤ J →
    ∀ {F : Finset G}, (∀ u ∈ F, u ∈ J) → (∀ κ ∈ J, ∃! u, u ∈ F ∧ u⁻¹ * κ ∈ J₀) →
    ∀ {I₀ : Type} [Fintype I₀] (y₀ : I₀ → G), Bridge.IsReps ι J₀ y₀ → ∀ {I : Type} [Fintype I] (y : I → G), Bridge.IsReps ι J y →
    ∀ (Φ : G → ℂ), (∀ γ g, Φ (ι γ * g) = Φ g) → (∀ k ∈ J₀, ∀ g, Φ (g * k) = Φ g) →
    ∑ i, ((Nat.card (Bridge.stab ι J₀ (y₀ i)) : ℂ))⁻¹ * Φ (y₀ i) =
      ∑ i, ((Nat.card (Bridge.stab ι J (y i)) : ℂ))⁻¹ * ∑ u ∈ F, Φ (y i * u) := by
  first | exact @GlobalTheory.ClassRefineBridge.sum_isReps_refine | exact GlobalTheory.ClassRefineBridge.sum_isReps_refine | (intros; apply GlobalTheory.ClassRefineBridge.sum_isReps_refine <;> assumption)
end _root_.GlobalTheory.T
