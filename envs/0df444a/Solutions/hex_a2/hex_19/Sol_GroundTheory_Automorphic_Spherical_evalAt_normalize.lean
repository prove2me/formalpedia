-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.evalAt_normalize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:28:34.980162+00:00
-- url     : https://prove2.me/submissions/6943cdfe-6dab-4c28-b46d-a73b8014da26

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Theorems.hex_2d.hex_ba.Thm_GroundTheory_Automorphic_Spherical_monomialChar_halfPoint
import Theorems.hex_ef.hex_0d.Thm_GroundTheory_Automorphic_Spherical_normalize_single
import Theorems.hex_86.hex_74.Thm_GroundTheory_Automorphic_Spherical_evalAt_single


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
theorem _root_.solution (z : Fin n → ℂˣ) (p : LaurentRing n) :
    evalAt z (normalize F n p) = evalAt (z * halfPoint F n) p := by
  have : (evalAt z).comp (normalize F n) = evalAt (z * halfPoint F n) := by
    refine AddMonoidAlgebra.algHom_ext (fun l => ?_) (Subsingleton.elim _ _)
    rw [AlgHom.comp_apply, normalize_single, evalAt_single, evalAt_single, map_mul,
      monomialChar_halfPoint]
    ring
  exact AlgHom.congr_fun this p
end GroundTheory.Automorphic.Spherical
