-- Prove2me | solution 1 for P2M_GlobalTheory_ParahoricConjBlocks_scal__25b0f72ec15d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:16:32.172691+00:00
-- url     : https://prove2.me/submissions/516d8c0b-3996-4e29-a2ec-85ddd737808a

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_46.hex_6c.Thm_GlobalTheory_ParahoricConjBlocks_val_lt_one_iff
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
    (valuation k y < 1 ∧ valuation k ((ϖ : k) ^ (-n) * y) < 1) ↔
      valuation k y ≤ valuation k ((ϖ : k) ^ (1 + max 0 n)) := by
  rw [val_lt_one_iff hϖ, val_lt_one_iff hϖ]
  have h0 : 0 < valuation k (ϖ : k) := (Valuation.pos_iff _).2 ϖ.ne_zero
  have h1 : valuation k (ϖ : k) ≤ 1 := (hϖ ▸ uniformizer_lt_one).le
  rw [map_mul, map_zpow₀, map_zpow₀, mul_comm (valuation k (ϖ : k) ^ (-n)),
    ← le_mul_inv_iff₀ (zpow_pos h0 _), ← _root_.zpow_neg, neg_neg, ← zpow_one_add₀ h0.ne']
  rcases le_total 0 n with hn | hn
  · rw [max_eq_right hn]
    have : valuation k (ϖ : k) ^ (1 + n) ≤ valuation k (ϖ : k) := by
      simpa using zpow_le_zpow_right_of_le_one₀ h0 h1 (show 1 ≤ 1 + n by omega)
    exact ⟨fun h => h.2, fun h => ⟨h.trans this, h⟩⟩
  · rw [max_eq_left hn, add_zero, zpow_one]
    have : valuation k (ϖ : k) ≤ valuation k (ϖ : k) ^ (1 + n) := by
      simpa using zpow_le_zpow_right_of_le_one₀ h0 h1 (show 1 + n ≤ 1 by omega)
    exact ⟨fun h => h.1, fun h => ⟨h, h.trans this⟩⟩
end GlobalTheory.ParahoricConjBlocks
