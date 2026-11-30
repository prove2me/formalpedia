-- Prove2me | solution 1 for P2M_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont___06104be5de52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:05:37.060706+00:00
-- url     : https://prove2.me/submissions/b0f24fb4-68ad-431e-ba33-b616823ed9b1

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
theorem _root_.solution : Continuous (fun p : ℝ × ℝ => Ψ p.1 p.2) := by
  unfold Ψ; fun_prop
end UpperTheory.Esk.UpperHalfPlaneCoordinates
