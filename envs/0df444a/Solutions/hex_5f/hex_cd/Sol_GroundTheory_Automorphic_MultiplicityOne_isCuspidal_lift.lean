-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.isCuspidal_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:48:53.704401+00:00
-- url     : https://prove2.me/submissions/183055e9-e194-4f16-b688-c5e3dbfda9d9

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Theorems.hex_62.hex_20.Thm_GroundTheory_Automorphic_MultiplicityOne_retract_mul_left
import Theorems.hex_fa.hex_34.Thm_GroundTheory_Automorphic_AutomorphicForm_measurableSet_unipFundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {ϕ : normOneGL K n → ℂ}
    (hϕ : ∀ r : ℕ, 0 < r → r < n → ∀ x : normOneGL K n,
      ∫ X in unipFundamentalDomain K n r, ϕ (unipOne K n r X * x) ∂unipMeasure K n r = 0) :
    IsCuspidal (lift ϕ) := by
  intro r hr hrn g
  rw [← hϕ r hr hrn (retract g)]
  unfold constantTerm
  refine setIntegral_congr_fun (measurableSet_unipFundamentalDomain (K := K) (n := n) (r := r))
    fun X _ => ?_
  show ϕ (retract ((unipOne K n r X : AdelicGLn.AdelicGL K n) * g)) = _
  rw [retract_mul_left]
end GroundTheory.Automorphic.MultiplicityOne
