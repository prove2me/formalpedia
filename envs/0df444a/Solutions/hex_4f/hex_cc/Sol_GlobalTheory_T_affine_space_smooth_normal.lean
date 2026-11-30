-- Prove2me | solution 1 for GlobalTheory.T.affine_space_smooth_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:32.564128+00:00
-- url     : https://prove2.me/submissions/bf934893-acff-497e-8f5d-c4cadbc26d98

import Mathlib
import Definitions.hex_d8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormal
import Mathlib
import Definitions.hex_f4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormalStatement
import Theorems.hex_0c.hex_97.Thm_GlobalTheory_affineSpace_over_integral_affine_open_smooth_integral_normal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (K : Type) [Field K] (s : X ⟶ Spec (.of K)), Smooth s → ∀ (V : X.Opens), IsAffineOpen V → IsIntegral V.toScheme → ∀ (ι : Type) [Finite ι], Smooth ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ∧ LocallyOfFiniteType ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ∧ IsIntegral 𝔸(ι; V.toScheme) ∧ ∀ t : 𝔸(ι; V.toScheme), IsIntegrallyClosed (𝔸(ι; V.toScheme).presheaf.stalk t) := by
  first | exact @GlobalTheory.affineSpace_over_integral_affine_open_smooth_integral_normal | exact GlobalTheory.affineSpace_over_integral_affine_open_smooth_integral_normal | (intros; apply GlobalTheory.affineSpace_over_integral_affine_open_smooth_integral_normal <;> assumption)
end _root_.GlobalTheory.T
