-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.whittakerOne_uOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:06:40.221782+00:00
-- url     : https://prove2.me/submissions/a97403a4-a372-4704-af74-ad8ce755055d

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
import Theorems.hex_2b.hex_33.Thm_GroundTheory_Automorphic_MultiplicityOne_whittakerOne_eq_whittaker_lift
import Theorems.hex_9d.hex_eb.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_uOne
import Theorems.hex_ff.hex_f4.Thm_GroundTheory_Automorphic_MultiplicityOne_continuous_lift
import Theorems.hex_21.hex_5a.Thm_GroundTheory_Automorphic_MultiplicityOne_isLeftInvariant_lift
import Theorems.hex_2d.hex_9b.Thm_GroundTheory_Automorphic_MultiplicityOne_whittaker_uGL_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.MultiplicityOne.coe_uOne



set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {ϕ : normOneGL K n → ℂ} (hc : Continuous ϕ)
    (hl : ∀ γ ∈ Γ₁, ∀ y, ϕ (γ * y) = ϕ y) (X : Pos n → 𝔸[K]) (x : normOneGL K n) :
    whittakerOne ϕ (uOne X * x) =
      (GroundTheory.Global.adelicChar K (supSum 0 X) : ℂ) * whittakerOne ϕ x := by
  rw [whittakerOne_eq_whittaker_lift, whittakerOne_eq_whittaker_lift, Subgroup.coe_mul, coe_uOne]
  exact whittaker_uGL_mul (continuous_lift hc) (isLeftInvariant_lift hl) X x
end GroundTheory.Automorphic.MultiplicityOne
