-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.retract_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:31:40.041161+00:00
-- url     : https://prove2.me/submissions/14d752b3-dc44-4855-a7f4-bd7ec811ef4d

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Theorems.hex_46.hex_33.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_retract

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
theorem _root_.solution (x : normOneGL K n) (g : AdelicGLn.AdelicGL K n) :
    retract ((x : AdelicGLn.AdelicGL K n) * g) = x * retract g := by
  ext1
  rw [coe_retract, Subgroup.coe_mul, coe_retract, map_mul, (mem_normOneGL_iff_detModule).1 x.2,
    one_mul, mul_assoc]
end GroundTheory.Automorphic.MultiplicityOne
