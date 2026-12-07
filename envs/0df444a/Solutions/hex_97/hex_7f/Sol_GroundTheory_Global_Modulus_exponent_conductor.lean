-- Prove2me | solution 1 for GroundTheory.Global.Modulus.exponent_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:58.405993+00:00
-- url     : https://prove2.me/submissions/e7d81e30-a4d8-4bc3-b87d-0617ea088dd0

import Mathlib
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Theorems.hex_9d.hex_51.Thm_GroundTheory_Global_finite_support_localConductorExponent
import Theorems.hex_b2.hex_58.Thm_GroundTheory_Global_multiplicity_finprod_asIdeal_pow_eq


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
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function
open scoped NumberField.LiesOver
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K]
variable (K) (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
variable {K}
open GroundTheory.Global.Modulus
namespace GroundTheory.Global.Modulus
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    (conductor K L).exponent v = localConductorExponent L v :=
  multiplicity_finprod_asIdeal_pow_eq (finite_support_localConductorExponent L) v
end GroundTheory.Global.Modulus
