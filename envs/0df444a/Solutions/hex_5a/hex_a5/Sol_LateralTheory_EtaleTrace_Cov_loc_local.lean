-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.loc_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:12.72089+00:00
-- url     : https://prove2.me/submissions/bd6cb6ed-3200-4f16-a204-104d1fd645fc

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (X : Scheme.{0}) [IsIntegral X] (x : X) : IsLocalRing (loc X x) :=
  IsLocalRing.of_surjective' (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    (RingHom.rangeRestrict_surjective _)
end LateralTheory.EtaleTrace.Cov
