-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.eq_of_zpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:49:37.505128+00:00
-- url     : https://prove2.me/submissions/239c0a42-d84a-48e5-bc1c-dc53c6f6a3da

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution {c a b : ℝ≥0} (h0 : 0 < c) (h1 : c < 1) (ha : c < a) (ha1 : a ≤ 1) (hb : c < b) (hb1 : b ≤ 1)
    {k l : ℤ} (h : c ^ k * a = c ^ l * b) : a = b := by
  have key : ∀ {a b : ℝ≥0} {k l : ℤ}, c < a → b ≤ 1 → c ^ k * a = c ^ l * b → ¬ k < l := by
    intro a b k l ha hb1 h hkl
    have h2 : c ^ l ≤ c ^ (k + 1) := zpow_le_zpow_right_of_le_one₀ h0 h1.le (by omega)
    have h3 : c ^ l * b ≤ c ^ k * c := by
      rw [zpow_add_one₀ h0.ne'] at h2
      exact (mul_le_of_le_one_right' hb1).trans h2
    have h4 : c ^ k * c < c ^ k * a := mul_lt_mul_of_pos_left ha (zpow_pos h0 k)
    exact absurd (h ▸ h4) (not_lt.2 h3)
  have hkl : k = l := le_antisymm (not_lt.1 (key hb ha1 h.symm)) (not_lt.1 (key ha hb1 h))
  subst hkl
  exact mul_left_cancel₀ (zpow_pos h0 k).ne' h
end GlobalTheory.K5.OkBasis
