-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.mulPullback_genX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:28.926584+00:00
-- url     : https://prove2.me/submissions/940cb26e-0bff-462f-840f-c359bb98bff0

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Theorems.hex_3f.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genX
import Theorems.hex_db.hex_f1.Thm_GroundTheory_Arith_Abelian_mulIsogeny_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
omit [DecidableEq F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℤ} (hn : n ≠ 0) :
    mulPullback W n hn (genX W) = aeval (genX W) (W.Φ n) / aeval (genX W) (W.ΨSq n) := by
  rw [mulPullback, Isogeny.comap_genX, mulIsogeny_alt]
end GroundTheory.Arith.Abelian
