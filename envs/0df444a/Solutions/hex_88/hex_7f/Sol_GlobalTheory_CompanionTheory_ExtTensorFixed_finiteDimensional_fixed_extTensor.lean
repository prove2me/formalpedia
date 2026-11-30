-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ExtTensorFixed.finiteDimensional_fixed_extTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T13:20:14.759225+00:00
-- url     : https://prove2.me/submissions/2650764e-bb92-488f-9026-e5d0d98ef37a

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_8e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalFixedTensor
import Theorems.hex_02.hex_bc.Thm_GlobalTheory_CompanionTheory_ExtTensorFixed_fixed_le_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExtTensorFixed
variable {G H V W X ι : Type} [DecidableEq ι] [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
namespace GlobalTheory.CompanionTheory.ExtTensorFixed
theorem _root_.solution : ∀ (G H V W : Type) [Group G] [Group H] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V)
    (σ : Representation ℂ H W) (K₁ : Subgroup G) (K₂ : Subgroup H),
    FiniteDimensional ℂ (GlobalTheory.PRep.fixed ρ K₁) → FiniteDimensional ℂ (GlobalTheory.PRep.fixed σ K₂) →
    FiniteDimensional ℂ (GlobalTheory.PRep.fixed (GlobalTheory.SmGL.extTensor ρ σ) (K₁.prod K₂)) := by
  intro G H V W _ _ _ _ _ _ ρ σ K₁ K₂ h₁ h₂
  exact Submodule.finiteDimensional_of_le (fixed_le_range ρ σ K₁ K₂)
end GlobalTheory.CompanionTheory.ExtTensorFixed
