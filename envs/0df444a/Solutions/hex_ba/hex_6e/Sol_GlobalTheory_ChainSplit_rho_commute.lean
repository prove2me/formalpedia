-- Prove2me | solution 1 for GlobalTheory.ChainSplit.rho_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:13:46.535549+00:00
-- url     : https://prove2.me/submissions/9f823d44-21be-4c16-a00e-3168b35ed7e7

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDistinctCharactersSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
open GlobalTheory GlobalTheory.ChainSplit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [CommMonoid G]
namespace GlobalTheory.ChainSplit
theorem _root_.solution (ρ : G →* Module.End ℂ V) (g h : G) : Commute (ρ g) (ρ h) := by
  show ρ g * ρ h = ρ h * ρ g
  rw [← map_mul, ← map_mul, mul_comm]
end GlobalTheory.ChainSplit
