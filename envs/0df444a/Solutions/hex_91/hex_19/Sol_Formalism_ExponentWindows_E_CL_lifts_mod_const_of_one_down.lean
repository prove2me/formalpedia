-- Prove2me | solution 1 for Formalism.ExponentWindows.E.CL.lifts_mod_const_of_one_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:59:12.837006+00:00
-- url     : https://prove2.me/submissions/37842fe9-a852-4c9d-874e-2e6c5b1f737d

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_84.hex_ee.Thm_Formalism_ExponentWindows_E_CL_NN_zero
import Theorems.hex_63.hex_a4.Thm_Formalism_ExponentWindows_E_CL_lift_L
import Theorems.hex_ae.hex_4f.Thm_Formalism_ExponentWindows_E_CL_extL_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.CL
theorem _root_.solution : ConstLiftD := by
  intro hM O _ _ _ ϖ hϖ ℓ ell r₁ r₂ a₀ rr p H b kind U₁ U₂ prL hS hL hr s₁ hs₁ hk₁ hth y hy
  obtain ⟨h2, hP, hsat₁, hsat₂, hup⟩ := hS
  obtain ⟨lam, ν, hν, rfl⟩ :=
    (hM O ϖ hϖ ℓ ell r₂ p H b kind U₂ h2 hP hsat₂ hup s₁ hs₁ hk₁ hth y).1 hy
  obtain ⟨lam₁, h₁⟩ := lift_L hL hr lam
  refine ⟨abelian₂ p H ell • cst lam₁, ν,
    (hM O ϖ hϖ ℓ ell r₁ p H b kind U₁ h2 hP hsat₁ hup s₁ hs₁ hk₁ hth _).2
      ⟨lam₁, 0, NN_zero _ _ _ _ _ _ _, by simp⟩, hν, ?_⟩
  rw [extL_term prL _ _ h₁, smul_add]
end Formalism.ExponentWindows.E.CL
