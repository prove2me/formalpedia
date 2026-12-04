-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.baseChangeIso_inv_toSpecBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:32:49.876437+00:00
-- url     : https://prove2.me/submissions/f698df17-b935-43bf-8893-ec6b01ba1191

import Mathlib
import Definitions.hex_dc.hex_0c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChangeTwist
import Definitions.hex_4f.hex_05.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChangeEmbed
import Theorems.hex_80.hex_4e.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isPullback_baseChange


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ} {Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution :
    (baseChangeIso A B n).inv ≫ toSpecBase B n = pullback.snd _ _ :=
  (isPullback_baseChange A B n).isoPullback_inv_snd
end GroundTheory.Arith.SchemeCoh.ProjSpace
