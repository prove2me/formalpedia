-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.trace_endTate_eq_degBilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:08.827286+00:00
-- url     : https://prove2.me/submissions/ad23b37f-0b87-42be-9526-1e788454ac40

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Theorems.hex_6b.hex_ab.Thm_GroundTheory_Arith_Abelian_TateCharpoly_degBilin_one
import Theorems.hex_16.hex_f2.Thm_GroundTheory_Arith_Abelian_trace_endTate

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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hℓF : (ℓ : F) ≠ 0) (a : isogEnd E) :
    LinearMap.trace ℤ_[ℓ] _ (endTate ℓ a) = ((degBilin a 1 : ℤ) : ℤ_[ℓ]) := by
  rw [trace_endTate hℓF, degBilin_one]
end GroundTheory.Arith.Abelian
