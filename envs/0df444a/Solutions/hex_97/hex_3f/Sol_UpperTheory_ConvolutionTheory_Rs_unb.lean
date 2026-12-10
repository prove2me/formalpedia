-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Rs.unb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:45:43.269541+00:00
-- url     : https://prove2.me/submissions/e771a457-afa5-463d-a637-87e8486b53de

import Definitions.hex_6b.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsRigClosed
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Theorems.hex_95.hex_5d.Thm_UpperTheory_ConvolutionTheory_Rs_conv1
import Theorems.hex_49.hex_38.Thm_PositivityTheory_RgJS_dirichlet_series_unbounded
import Theorems.hex_9a.hex_8a.Thm_PositivityTheory_RgJS_euler_product_log_bound
import Theorems.hex_67.hex_ea.Thm_PositivityTheory_RgJS_landauL
import Theorems.hex_40.hex_84.Thm_PositivityTheory_RgJS_newton_identities_low_degree
import Theorems.hex_ec.hex_b0.Thm_PositivityTheory_RgJS_removable_singularity_holds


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
theorem _root_.solution : Unb := dirichlet_series_unbounded landauL newton_identities_low_degree euler_product_log_bound removable_singularity_holds conv1
end UpperTheory.ConvolutionTheory.Rs
