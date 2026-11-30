-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.hasSum_LFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:19:01.021908+00:00
-- url     : https://prove2.me/submissions/0f91f6d5-71a7-47a8-b9d6-7b5136e89c06

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f2.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SummableAbsNormRpowInv
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Theorems.hex_07.hex_b6.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_apply
import Theorems.hex_0f.hex_d3.Thm_GroundTheory_Global_HeckeCharacter_summable_norm_coeffTerm
import Theorems.hex_47.hex_07.Thm_GroundTheory_Global_HeckeCharacter_LFunction_eq_tsum_coeffTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain WithZero FractionalIdeal Function Ideal
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.HeckeCharacter
variable {K : Type*} [Field K] [NumberField K] (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦ χ.coeff I * (absNorm I : ℂ) ^ (-s)) (χ.LFunction s) := by
  have hfun : (fun I : Ideal (𝓞 K) ↦ χ.coeff I * (absNorm I : ℂ) ^ (-s)) = χ.coeffTerm s :=
    funext fun I ↦ by rw [coeffTerm_apply, Complex.cpow_neg, div_eq_mul_inv]
  rw [χ.LFunction_eq_tsum_coeffTerm hs, hfun]
  exact ((χ.summable_norm_coeffTerm hs).of_norm).hasSum
end GroundTheory.Global.HeckeCharacter
