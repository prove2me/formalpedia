-- Prove2me | solution 1 for P2M_GlobalTheory_ParahoricConjBlocks_scal__2d501a600938
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:37:10.89283+00:00
-- url     : https://prove2.me/submissions/674414c6-c306-4def-bc17-9d8b459b091d

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ParahoricConjBlocks
theorem _root_.solution {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (y : k) (n : ℤ) :
    (valuation k y ≤ 1 ∧ valuation k (y * (ϖ : k) ^ n) ≤ 1) ↔
      valuation k y ≤ valuation k ((ϖ : k) ^ max 0 (-n)) := by
  have h0 : 0 < valuation k (ϖ : k) := (Valuation.pos_iff _).2 ϖ.ne_zero
  have h1 : valuation k (ϖ : k) ≤ 1 := (hϖ ▸ uniformizer_lt_one).le
  rw [map_mul, map_zpow₀, map_zpow₀, ← le_mul_inv_iff₀ (zpow_pos h0 n), one_mul, ← _root_.zpow_neg]
  rcases le_total 0 n with hn | hn
  · rw [max_eq_left (by omega), zpow_zero]
    have : (1 : ValueGroupWithZero k) ≤ valuation k (ϖ : k) ^ (-n) := by
      simpa using zpow_le_zpow_right_of_le_one₀ h0 h1 (show -n ≤ 0 by omega)
    exact ⟨fun h => h.1, fun h => ⟨h, h.trans this⟩⟩
  · rw [max_eq_right (by omega)]
    have : valuation k (ϖ : k) ^ (-n) ≤ 1 := by
      simpa using zpow_le_zpow_right_of_le_one₀ h0 h1 (show 0 ≤ -n by omega)
    exact ⟨fun h => h.2, fun h => ⟨h.trans this, h⟩⟩
end GlobalTheory.ParahoricConjBlocks
