-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isCoherent_pullback_reesPr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:07:00.637505+00:00
-- url     : https://prove2.me/submissions/4d3266f0-534a-4db9-9ed2-7a9bc66f8aae

import Mathlib
import Definitions.hex_62.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesRing
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
import Theorems.hex_2a.hex_50.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}} [X.Over (Spec (.of A))]
  (F : X.Modules)
variable {I F}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hF : IsCoherent F) :
    IsCoherent ((Scheme.Modules.pullback (reesPr I X)).obj F) :=
  isCoherent_pullback _ hF
end GroundTheory.Arith.SchemeCoh
