-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.etaOf_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:21:23.406206+00:00
-- url     : https://prove2.me/submissions/4e0b8b9e-839b-4153-83cf-d865051ed904

import Definitions.hex_1c.hex_8d.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_DeuringHeilbronnM
import Definitions.hex_42.hex_fd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTEOf
import Theorems.hex_d2.hex_67.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_eOf_exc
import Theorems.hex_92.hex_3a.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_etaOf_some
import Theorems.hex_64.hex_35.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_etaOf_none
import Theorems.hex_17.hex_05.Thm_Formalism_ZeroFreeDirichlet_excBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Complex Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds Formalism.ZeroFreeDirichlet
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) [NeZero M], 3 ≤ M → c * (M : ℝ) ^ (-ε) ≤ etaOf M := by
  obtain ⟨c, hc, hb⟩ := Formalism.ZeroFreeDirichlet.excBound ε hε
  refine ⟨min 1 (c * Real.log 3), lt_min one_pos (mul_pos hc (Real.log_pos (by norm_num))), fun M _ hM => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hpow : (M : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hpow0 : 0 < (M : ℝ) ^ (-ε) := Real.rpow_pos_of_pos (by linarith) _
  have hle1 : min 1 (c * Real.log 3) * (M : ℝ) ^ (-ε) ≤ 1 := by
    calc min 1 (c * Real.log 3) * (M : ℝ) ^ (-ε) ≤ 1 * 1 :=
          mul_le_mul (min_le_left _ _) hpow hpow0.le zero_le_one
      _ = 1 := one_mul 1
  rcases hE : eOf M with _ | ⟨χ₁, β₁⟩
  · rw [etaOf_none M hE]
    exact hle1
  · rw [etaOf_some M χ₁ β₁ hE]
    have hex := eOf_exc M (χ₁, β₁) hE
    have hβ := hb M χ₁ β₁ hex.1 hex.2.1 hex.2.2.1
    have hlog3 : Real.log 3 ≤ Real.log M := Real.log_le_log (by norm_num) (by exact_mod_cast hM)
    have hlogM : 0 ≤ Real.log M := le_trans (Real.log_nonneg (by norm_num)) hlog3
    have h1 : c * (M : ℝ) ^ (-ε) ≤ 1 - β₁ := by linarith
    apply le_min hle1
    calc min 1 (c * Real.log 3) * (M : ℝ) ^ (-ε) ≤ (c * Real.log 3) * (M : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpow0.le
      _ ≤ (c * Real.log M) * (M : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 hc.le) hpow0.le
      _ = (c * (M : ℝ) ^ (-ε)) * Real.log M := by ring
      _ ≤ (1 - β₁) * Real.log M := mul_le_mul_of_nonneg_right h1 hlogM
end Formalism.HermitianLattices.Ext.PrimesInProgressions
