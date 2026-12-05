-- Prove2me | solution 1 for GlobalTheory.TwistChoice.TwoSteps.mono
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:04:37.235166+00:00
-- url     : https://prove2.me/submissions/47ce0092-c486-4ea0-b667-b328ff18e91d

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
theorem solution {𝓡 𝓡' : ∀ D₁ : D7, IntegralHeckeForms.XD D₁ → Set (TwPack D₁) → Prop} {A : Finset ℕ} (h : TwoSteps 𝓡 A D₀ E₀)
    (h' : ∀ D₁ E₁ V, 𝓡 D₁ E₁ V → 𝓡' D₁ E₁ V) : TwoSteps 𝓡' A D₀ E₀ := by
  exact fun U hU =>
  let ⟨D₁, E₁, h1, h2, h3, h4, h5⟩ := h U hU
  ⟨D₁, E₁, h1, h2, h3, h4, h' _ _ _ h5⟩
