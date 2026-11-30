-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.tqis.acyc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:57:44.567622+00:00
-- url     : https://prove2.me/submissions/784f41e7-d047-432d-9e61-64573a83e3fa

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory.EtaleFoundations.acyc
namespace LateralTheory.EtaleFoundations.tqis
theorem _root_.solution (hI : acycIff) (hC : column) (hS : stair) : LateralTheory.EtaleFoundations.tqis.acyc := by
  intro R _ C J T a b _ _ τ hτ hJ hCa
  exact (hI R T).2 (hS R a b τ hτ (hC R C J hJ ((hI R C).1 hCa)))
end LateralTheory.EtaleFoundations.tqis
