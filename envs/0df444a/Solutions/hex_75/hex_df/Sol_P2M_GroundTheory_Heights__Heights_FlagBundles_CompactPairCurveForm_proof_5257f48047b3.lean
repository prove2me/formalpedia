-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_CompactPairCurveForm_proof_5257f48047b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:56:20.541165+00:00
-- url     : https://prove2.me/submissions/aa1777a5-bec5-4e30-9322-a72df6671531

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_e2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PCompactPairCurveForm
import Theorems.hex_ae.hex_33.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_eq_laplacian_32a06e3c8453
import Theorems.hex_ea.hex_98.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_fubiniStudy_69d6841a0c44
import Theorems.hex_6d.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integral_fubiniStudy_density_52a90ec8902b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped ComplexConjugate
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace CompactPairCurveForm
theorem _root_.solution : CompactPairCurveForm.Statement :=
  ⟨ddcDensity_eq_laplacian, ddcDensity_fubiniStudy, integral_fubiniStudy_density⟩
end CompactPairCurveForm
end GroundTheory.Heights₂.Heights.FlagBundles
