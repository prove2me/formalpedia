-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.normalize_yElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:27:14.95269+00:00
-- url     : https://prove2.me/submissions/6c1228e2-19f5-45e0-9be6-8bb004e8aad6

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Theorems.hex_23.hex_46.Thm_GroundTheory_Automorphic_Spherical_rhoPair_single
import Theorems.hex_46.hex_88.Thm_GroundTheory_Automorphic_Spherical_sqrtQ_sq
import Theorems.hex_ef.hex_0d.Thm_GroundTheory_Automorphic_Spherical_normalize_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra AddMonoidAlgebra
open scoped NNReal
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (i : Fin n) :
    normalize F n (yElt F i) = sqrtQ F ^ ((n : ℤ) - 1) • monomial (Pi.single i 1) := by
  rw [yElt, normalize_single, smul_single', mul_one, halfModulus_eq, rhoPair_single, ← sqrtQ_sq,
    ← pow_mul, ← zpow_natCast, ← zpow_add₀ sqrtQ_ne_zero]
  congr 2
  have := i.is_lt
  push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + (i : ℕ) ≤ n by omega)]
  ring
end GroundTheory.Automorphic.Spherical
