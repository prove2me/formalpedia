-- Prove2me | solution 1 for LateralTheory.E.HKCoprodPf.HKCoprod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:50:43.787174+00:00
-- url     : https://prove2.me/submissions/9e37bd55-c363-4ea3-94b8-ca5efa5922ac

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_f3.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_HKCoprodPf
import Theorems.hex_9b.hex_44.Thm_LateralTheory_E_HKCoprodPf_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.HKCoprodPf
set_option synthInstance.maxHeartbeats 400000
namespace LateralTheory.E.HKCoprodPf
theorem _root_.solution : LateralTheory.E.CoprodPf.HKCoprod := by
  intro R _ ι K c hc F n
  have h1 : HasColimitsOfSize.{1, 1} (Shv R) := IsGrothendieckAbelian.hasColimits.{1} (Shv R)
  have h0 : HasColimitsOfSize.{0, 0} (Shv R) := hasColimitsOfSizeShrink.{0, 0, 1, 1} (Shv R)
  have : HasColimitsOfShape (Discrete ι) (Shv R) := inferInstance
  exact bij c (fun p => isColimitOfPreserves (HomologicalComplex.eval _ _ p) hc) n
end LateralTheory.E.HKCoprodPf
