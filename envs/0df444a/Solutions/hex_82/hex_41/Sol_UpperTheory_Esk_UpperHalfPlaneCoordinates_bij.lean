-- Prove2me | solution 1 for UpperTheory.Esk.UpperHalfPlaneCoordinates.bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:14:30.707275+00:00
-- url     : https://prove2.me/submissions/3a892f6d-e013-4268-a208-bb3ab1c9ee86

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UpperHalfPlaneCoordinates
namespace UpperTheory.Esk.UpperHalfPlaneCoordinates
theorem _root_.solution : Function.Bijective (fun p : ℝ × {y : ℝ // y ≠ 0} => pt p.1 p.2.1 p.2.2) := by
  constructor
  · rintro ⟨x, y, hy⟩ ⟨x', y', hy'⟩ h
    have h' : (y : ℂ) * (x + Complex.I) = (y' : ℂ) * (x' + Complex.I) := congrArg Subtype.val h
    have him := congrArg Complex.im h'
    have hre := congrArg Complex.re h'
    simp at him hre
    subst him
    have : x = x' := mul_left_cancel₀ hy hre
    subst this; rfl
  · rintro ⟨z, hz⟩
    refine ⟨(z.re / z.im, ⟨z.im, hz⟩), ?_⟩
    apply Subtype.ext
    show (z.im : ℂ) * ((z.re / z.im : ℝ) + Complex.I) = z
    apply Complex.ext <;> simp; field_simp
end UpperTheory.Esk.UpperHalfPlaneCoordinates
