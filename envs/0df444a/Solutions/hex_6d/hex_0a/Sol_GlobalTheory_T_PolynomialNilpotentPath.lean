-- Prove2me | solution 1 for GlobalTheory.T.PolynomialNilpotentPath
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:29.759622+00:00
-- url     : https://prove2.me/submissions/545a672d-c345-494e-adcd-513c7024a975

import Mathlib
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_36.hex_5f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_AbsoluteL2Bound
import Definitions.hex_0e.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPathStatement
import Theorems.hex_c3.hex_12.Thm_GlobalTheory_CompanionTheory_PolyNilGrad_polyNilPath
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CompanionTheory.RgExh.Dec.L.PolyNilPath := by
  first | exact @GlobalTheory.CompanionTheory.PolyNilGrad.polyNilPath | exact GlobalTheory.CompanionTheory.PolyNilGrad.polyNilPath | (intros; apply GlobalTheory.CompanionTheory.PolyNilGrad.polyNilPath <;> assumption)
end _root_.GlobalTheory.T
