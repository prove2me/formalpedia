-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.paramChar_torusLevi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:29:02.965142+00:00
-- url     : https://prove2.me/submissions/202dccfd-529a-489c-a6d1-078f42c918ff

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Theorems.hex_2d.hex_ba.Thm_GroundTheory_Automorphic_Spherical_monomialChar_halfPoint
import Theorems.hex_38.hex_93.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_torusPow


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
theorem _root_.solution (z : Fin n → ℂˣ) (l : Fin n → ℤ) :
    paramChar F z (torusLevi F n l) = monomialChar l z := by
  change monomialChar (iwasawaExponent F n (torusPow F n l)) (z * halfPoint F n) *
    invSqrtModular F n id (leviIncl (torusLevi F n l)) = _
  have h1 : leviIncl (torusLevi F n l) = torusBorel F n l := Subtype.ext rfl
  rw [iwasawaExponent_torusPow, h1, map_mul, monomialChar_halfPoint]
  have h2 : invSqrtModular F n id (torusBorel F n l) = (halfModulus F l)⁻¹ := rfl
  rw [h2, mul_assoc, mul_inv_cancel₀ (halfModulus_ne_zero l), mul_one]
end GroundTheory.Automorphic.Spherical
