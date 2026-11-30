-- Prove2me | solution 1 for LateralTheory.E.CoverIntegralClosure.inj_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:17.059299+00:00
-- url     : https://prove2.me/submissions/d661964e-2b96-42ed-83b4-f34bd4b94bae

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_27.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_CoverIntegralClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CoverIntegralClosure
namespace LateralTheory.E.CoverIntegralClosure
theorem _root_.solution (P : Type) [CommRing P] [IsDomain P] :
    Function.Injective (algebraMap (integralClosure P (AlgebraicClosure (FractionRing P))) (AlgebraicClosure (FractionRing P))) :=
  Subtype.val_injective
end LateralTheory.E.CoverIntegralClosure
