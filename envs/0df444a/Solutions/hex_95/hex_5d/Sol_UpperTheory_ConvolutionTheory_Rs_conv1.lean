-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Rs.conv1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:37:39.989806+00:00
-- url     : https://prove2.me/submissions/11a43a53-df15-4670-81e5-e714eed11bbe

import Definitions.hex_6b.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsRigClosed
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Theorems.hex_e0.hex_43.Thm_PositivityTheory_RgJS_convergence_of_landau_euler
import Theorems.hex_9a.hex_8a.Thm_PositivityTheory_RgJS_euler_product_log_bound
import Theorems.hex_67.hex_ea.Thm_PositivityTheory_RgJS_landauL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Rs
open PositivityTheory.RgJS
namespace UpperTheory.ConvolutionTheory.Rs
theorem _root_.solution : Conv1 := convergence_of_landau_euler landauL euler_product_log_bound
end UpperTheory.ConvolutionTheory.Rs
