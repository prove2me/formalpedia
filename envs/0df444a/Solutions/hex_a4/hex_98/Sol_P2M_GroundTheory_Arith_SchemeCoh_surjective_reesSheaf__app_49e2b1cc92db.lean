-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_surjective_reesSheaf__app_49e2b1cc92db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:16:51.047453+00:00
-- url     : https://prove2.me/submissions/32904543-e830-49b0-b673-def2b64d1474

import Mathlib
import Definitions.hex_62.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesRing
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
import Theorems.hex_a7.hex_7d.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback_reesPr
import Theorems.hex_c1.hex_60.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_reesTarget
import Theorems.hex_79.hex_8b.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78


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
theorem _root_.solution (hF : IsCoherent F) {W : (reesScheme I X).Opens}
    (hW : IsAffineOpen W) : Function.Surjective ((reesSheafπ I F).app W) := by
  have := (isCoherent_pullback_reesPr (I := I) hF).1
  have := isQuasicoherent_reesTarget (I := I) hF
  exact surjective_cokernel_π_app (kernel.ι (reesUnit I F)) hW
end GroundTheory.Arith.SchemeCoh
