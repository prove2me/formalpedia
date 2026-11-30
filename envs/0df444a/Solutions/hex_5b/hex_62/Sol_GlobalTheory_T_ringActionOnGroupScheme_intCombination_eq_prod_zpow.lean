-- Prove2me | solution 1 for GlobalTheory.T.ringActionOnGroupScheme_intCombination_eq_prod_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:12.775832+00:00
-- url     : https://prove2.me/submissions/f1d7bb86-aeac-4e84-9d5e-271a1b81ab35

import Mathlib
import Definitions.hex_c1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionOnGroupSchemeIntCombinationEqProdZpow
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_b1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionOnGroupSchemeIntCombinationEqProdZpowStatement
import Theorems.hex_ac.hex_fb.Thm_GlobalTheory_ActSum_act_sum_zsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (O : Type) [Ring O] (act : O → (A ⟶ A)), IsRAct A act → ∀ (r : ℕ) (e : Fin r → O) (c : Fin r → ℤ), act (∑ k, c k • e k) = ∏ k, act (e k) ^ c k := by
  first | (exact @GlobalTheory.ActSum.act_sum_zsmul) | (exact GlobalTheory.ActSum.act_sum_zsmul) | (intros; apply GlobalTheory.ActSum.act_sum_zsmul  <;> assumption)
end _root_.GlobalTheory.T
