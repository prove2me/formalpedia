-- Prove2me | solution 1 for GlobalTheory.T.commutatorPairing_swap_eq_of_swap_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:06:08.586131+00:00
-- url     : https://prove2.me/submissions/249e9d51-3a0c-477e-8998-08a25dbfc685

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingSwapEqOfSwapInvariant
import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_e0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingSwapEqOfSwapInvariantStatement
import Theorems.hex_bb.hex_84.Thm_GlobalTheory_SwapPairing_weilIs_swap_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (P : LB (G2 A).left), IsAbelianScheme A → P.IsLB → LBIso P (P.pull (lift (snd A A) (fst A A)).left) → ∀ (n : ℤ) (T : Over S) (u v : T ⟶ A) (c c' : Γ(T.left, ⊤)ˣ), Out.WeilIs (G2 A) P n (lift 1 u) (lift v 1) c → Out.WeilIs (G2 A) P n (lift u 1) (lift 1 v) c' → c = c' := by
  first | (exact @GlobalTheory.SwapPairing.weilIs_swap_eq) | (exact GlobalTheory.SwapPairing.weilIs_swap_eq) | (intros; apply GlobalTheory.SwapPairing.weilIs_swap_eq  <;> assumption)
end _root_.GlobalTheory.T
