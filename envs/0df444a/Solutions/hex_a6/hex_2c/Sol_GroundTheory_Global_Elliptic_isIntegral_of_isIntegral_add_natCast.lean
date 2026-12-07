-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.isIntegral_of_isIntegral_add_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:48.658471+00:00
-- url     : https://prove2.me/submissions/7478bce3-46c5-4712-a862-26b1f20fd800

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
import Theorems.hex_01.hex_f9.Thm_GroundTheory_Global_Elliptic_IsPeriodic_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
variable {F : Type*} [Field F] [Algebra F ℂ] (A : WeierstrassCurve F)
omit [Algebra F ℂ]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {B : Type*} [CommRing B] [Algebra F B] {x : B} (n : ℕ)
    (hx : IsIntegral F (x + n)) : IsIntegral F x := by
  have h := hx.sub (isIntegral_algebraMap (R := F) (x := (n : F)))
  rwa [map_natCast, add_sub_cancel_right] at h
end GroundTheory.Global.Elliptic
