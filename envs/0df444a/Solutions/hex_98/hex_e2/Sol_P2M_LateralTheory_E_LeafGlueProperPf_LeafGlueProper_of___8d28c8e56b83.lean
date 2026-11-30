-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafGlueProperPf_LeafGlueProper_of___8d28c8e56b83
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:19:42.47658+00:00
-- url     : https://prove2.me/submissions/0bfa75c3-070d-435c-9411-a3c729e7f55d

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Theorems.hex_e9.hex_9a.Thm_LateralTheory_E_LeafGlueProperPf_LeafGlueProper_of
import Theorems.hex_a5.hex_ee.Thm_LateralTheory_E_LeafGlueProperPf_glued_affine_curve_stalks_integrally_closed
import Theorems.hex_8b.hex_11.Thm_LateralTheory_E_LeafGlueProperPf_glued_affine_curve_is_integral_scheme

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf
namespace LateralTheory.E.LeafGlueProperPf
theorem _root_.solution (h1 : LeafGlueExists) (h4 : LeafGlueDim) (h5 : LeafGlueIsProper) (h6 : LeafGlueGeneric) :
    LateralTheory.E.LeafNormalModelPf.LeafGlueProper :=
  LeafGlueProper_of h1 glued_affine_curve_is_integral_scheme glued_affine_curve_stalks_integrally_closed h4 h5 h6
end LateralTheory.E.LeafGlueProperPf
