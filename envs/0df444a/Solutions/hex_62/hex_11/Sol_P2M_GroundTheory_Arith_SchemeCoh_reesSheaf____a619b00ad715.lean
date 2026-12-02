-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_reesSheaf____a619b00ad715
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:13:19.708614+00:00
-- url     : https://prove2.me/submissions/9af693d6-0d54-4f86-b4bf-e1f0d880ad7a

import Mathlib
import Definitions.hex_62.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesRing
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase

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
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution : reesSheafπ I F ≫ reesSheafι I F = reesUnit I F :=
  Abelian.coimage.fac (reesUnit I F)
end GroundTheory.Arith.SchemeCoh
