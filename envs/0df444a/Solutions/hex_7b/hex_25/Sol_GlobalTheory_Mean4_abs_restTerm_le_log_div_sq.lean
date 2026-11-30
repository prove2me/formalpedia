-- Prove2me | solution 1 for GlobalTheory.Mean4.abs_restTerm_le_log_div_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:02:19.734178+00:00
-- url     : https://prove2.me/submissions/46a2f7e8-9548-4d83-87c9-35b2810eac7d

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescriptionStatement
import Definitions.hex_dd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderSumConverges
import Theorems.hex_44.hex_ad.Thm_GlobalTheory_Mean4_abs_tsum_geom_bdd_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution {D : D7} (Y : ShimX D.what₂.Tau) (Q : D.what₂.Tau → ℕ → Pol D.what₂.Tau Y.N) :
    ∃ C : ℝ, ∀ p : ℕ, 2 ≤ p → |restTerm Y p Q| ≤ C * (Real.log p * ((p : ℝ) ^ 2)⁻¹) := by
  let M : D.what₂.Tau → ℕ → ℝ := fun τ k => ∑ σ, |Y.chern (chLie Y.j (k - 1) σ * Q τ k)|
  refine ⟨∑ τ, ∑ k ∈ Finset.Icc 2 Y.N, (Nat.factorial k : ℝ) * (2 * M τ k), fun p hp => ?_⟩
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  unfold restTerm
  rw [abs_mul, abs_of_nonneg hl, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hl
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk2
  have hr : ((p : ℝ) ^ k)⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hpk
  have hr2 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hM : 0 ≤ M τ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (abs_tsum_geom_bdd_le _ (M τ k) _ (by positivity) (hr.trans hr2) (fun n => ?_)).trans ?_
  · exact Finset.single_le_sum (f := fun σ => |Y.chern (chLie Y.j (k - 1) σ * Q τ k)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  · gcongr
end GlobalTheory.Mean4
