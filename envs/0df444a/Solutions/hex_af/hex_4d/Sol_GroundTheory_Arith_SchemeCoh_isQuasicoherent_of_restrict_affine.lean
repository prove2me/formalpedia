-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isQuasicoherent_of_restrict_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:07:43.928635+00:00
-- url     : https://prove2.me/submissions/94cf98d8-55ed-483e-be5c-8c1c1b4d500a

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_82.hex_03.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_restrict_fromSpec
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (M : Y.Modules) {ι : Type u} (V : ι → Y.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : iSup V = ⊤)
    (h : ∀ i, (M.restrict (V i).ι).IsQuasicoherent) : M.IsQuasicoherent :=
  isQuasicoherent_of_restrict M V hcov fun i =>
    nonempty_presentation_restrict M (hV i) (isQuasicoherent_restrict_fromSpec M (hV i) (h i))
end GroundTheory.Arith.SchemeCoh
