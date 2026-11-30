-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.TateCharpoly.degBilin_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:24:16.20105+00:00
-- url     : https://prove2.me/submissions/fd200d11-9131-401c-baa0-ca11e9e390ec

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Theorems.hex_58.hex_0e.Thm_GroundTheory_Arith_Abelian_TateCharpoly_degBilin_homId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable {ℓ}
open GroundTheory.Arith.Abelian.TateCharpoly
namespace GroundTheory.Arith.Abelian.TateCharpoly
theorem _root_.solution (a : isogEnd E) : degBilin a 1 = 1 + homDeg a - homDeg (1 - a) :=
  degBilin_homId a
end GroundTheory.Arith.Abelian.TateCharpoly
