-- Prove2me | solution 1 for Chemotaxis.Paper2.Lemma_2_5_full_statement
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:48:22.825288+00:00
-- url     : https://prove2.me/submissions/f89efa20-f404-4eda-8473-69164ed3f57a

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Psi_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Psi_beta beta := by
  unfold Psi_beta
  positivity
lemma Psi_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Psi_beta beta := by
  unfold Psi_beta
  positivity
lemma Psi_beta_zero :
    Psi_beta 0 = 0 := by
  norm_num [Psi_beta]
lemma beta_div_one_add_beta_hasDerivAt {beta : ℝ} (hbeta : 0 < beta) :
    HasDerivAt (fun b : ℝ => b / (1 + b)) (1 / (1 + beta) ^ 2) beta := by
  have hden : 1 + beta ≠ 0 := by linarith
  have hden_deriv : HasDerivAt (fun b : ℝ => 1 + b) 1 beta := by
    have hsimpa := ((hasDerivAt_const beta (1 : ℝ)).add (hasDerivAt_id beta))
    simp only [zero_add] at hsimpa
    exact hsimpa
  have hraw :
      HasDerivAt (fun b : ℝ => b / (1 + b))
        ((1 * (1 + beta) - beta * 1) / (1 + beta) ^ 2) beta := by
    have hsimpa := (hasDerivAt_id beta).div hden_deriv hden
    exact hsimpa
  convert hraw using 1
  field_simp [hden]
  ring_nf
lemma Psi_beta_hasDerivAt_raw {beta : ℝ} (hbeta : 0 < beta) :
    HasDerivAt Psi_beta
      ((1 / (1 + beta) ^ 2) * (1 + beta) *
          (beta / (1 + beta)) ^ ((1 + beta) - 1) +
        1 * (beta / (1 + beta)) ^ (1 + beta) *
          Real.log (beta / (1 + beta)))
      beta := by
  have hbase : 0 < beta / (1 + beta) := by positivity
  have hexp_deriv : HasDerivAt (fun b : ℝ => 1 + b) 1 beta := by
    have hsimpa := ((hasDerivAt_const beta (1 : ℝ)).add (hasDerivAt_id beta))
    simp only [zero_add] at hsimpa
    exact hsimpa
  unfold Psi_beta
  exact (beta_div_one_add_beta_hasDerivAt hbeta).rpow
    hexp_deriv hbase
lemma Psi_beta_deriv_raw {beta : ℝ} (hbeta : 0 < beta) :
    deriv Psi_beta beta =
      (1 / (1 + beta) ^ 2) * (1 + beta) *
          (beta / (1 + beta)) ^ ((1 + beta) - 1) +
        1 * (beta / (1 + beta)) ^ (1 + beta) *
          Real.log (beta / (1 + beta)) :=
  (Psi_beta_hasDerivAt_raw hbeta).deriv
lemma Psi_beta_deriv_eq {beta : ℝ} (hbeta : 0 < beta) :
    deriv Psi_beta beta =
      Psi_beta beta * (1 / beta + Real.log (beta / (1 + beta))) := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hq_pos : 0 < beta / (1 + beta) := div_pos hbeta hden_pos
  have hpow :
      (beta / (1 + beta)) ^ ((1 + beta) - 1) =
        (beta / (1 + beta)) ^ (1 + beta) / (beta / (1 + beta)) := by
    simpa using Real.rpow_sub hq_pos (1 + beta) 1
  rw [Psi_beta_deriv_raw hbeta]
  unfold Psi_beta
  rw [hpow]
  field_simp [ne_of_gt hbeta, ne_of_gt hden_pos, ne_of_gt hq_pos]
lemma Psi_beta_log_factor_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < 1 / beta + Real.log (beta / (1 + beta)) := by
  have hx_pos : 0 < 1 + 1 / beta := by positivity
  have hx_ne : 1 + 1 / beta ≠ 1 := by
    intro h
    have hinv_pos : 0 < 1 / beta := by positivity
    linarith
  have hlog_lt := Real.log_lt_sub_one_of_pos hx_pos hx_ne
  have hquot : beta / (1 + beta) = (1 + 1 / beta)⁻¹ := by
    field_simp [ne_of_gt hbeta, ne_of_gt (by linarith : 0 < 1 + beta)]
    ring
  rw [hquot, Real.log_inv]
  linarith
lemma Psi_beta_deriv_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < deriv Psi_beta beta := by
  rw [Psi_beta_deriv_eq hbeta]
  exact mul_pos (Psi_beta_pos hbeta) (Psi_beta_log_factor_pos hbeta)
lemma Psi_beta_strictMonoOn_Ioi :
    StrictMonoOn Psi_beta (Set.Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro beta hbeta
    exact (Psi_beta_hasDerivAt_raw hbeta).continuousAt.continuousWithinAt
  · intro beta hbeta
    exact Psi_beta_deriv_pos (by simpa using hbeta)
lemma Psi_beta_lt_self {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta < beta := by
  unfold Psi_beta
  have hden_pos : 0 < 1 + beta := by linarith
  have hbase_pos : 0 < beta / (1 + beta) := div_pos hbeta hden_pos
  have hbase_lt_one : beta / (1 + beta) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  calc
    (beta / (1 + beta)) ^ (1 + beta) < beta / (1 + beta) :=
      Real.rpow_lt_self_of_lt_one hbase_pos hbase_lt_one (by linarith)
    _ < beta := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
lemma Psi_beta_le_self {beta : ℝ} (hbeta : 0 ≤ beta) :
    Psi_beta beta ≤ beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Psi_beta_zero]
  · exact le_of_lt (Psi_beta_lt_self (lt_of_le_of_ne hbeta (Ne.symm hzero)))
lemma Psi_beta_eq_at_inv {beta : ℝ} (hbeta : 0 < beta) :
    beta * (1 / beta) / (1 + 1 / beta) ^ (1 + beta) = Psi_beta beta := by
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  have hden_pos : 0 < 1 + beta := by linarith
  have hbase :
      1 + 1 / beta = (1 + beta) / beta := by
    field_simp [hbeta_ne]
    ring
  have hquot :
      (1 + beta) / beta = (beta / (1 + beta))⁻¹ := by
    field_simp [hbeta_ne, ne_of_gt hden_pos]
  have hfrac_nonneg : 0 ≤ beta / (1 + beta) :=
    div_nonneg hbeta.le hden_pos.le
  unfold Psi_beta
  rw [show beta * (1 / beta) = 1 by field_simp [hbeta_ne]]
  rw [hbase, hquot, Real.inv_rpow hfrac_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (div_pos hbeta hden_pos) (1 + beta))]
lemma one_add_inv_tendsto_one_atTop :
    Tendsto (fun beta : ℝ => 1 + 1 / beta) atTop (𝓝 1) := by
  have hinv : Tendsto (fun beta : ℝ => 1 / beta) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  simpa using tendsto_const_nhds.add hinv
lemma one_add_inv_rpow_one_add_tendsto_exp :
    Tendsto (fun beta : ℝ => (1 + 1 / beta) ^ (1 + beta)) atTop
      (𝓝 (Real.exp 1)) := by
  have hp : Tendsto (fun beta : ℝ => (1 + 1 / beta) ^ beta) atTop
      (𝓝 (Real.exp 1)) := by
    simpa [one_div] using Real.tendsto_one_add_div_rpow_exp 1
  have hbase : Tendsto (fun beta : ℝ => 1 + 1 / beta) atTop (𝓝 1) :=
    one_add_inv_tendsto_one_atTop
  have heq :
      (fun beta : ℝ => (1 + 1 / beta) ^ beta * (1 + 1 / beta)) =ᶠ[atTop]
        fun beta : ℝ => (1 + 1 / beta) ^ (1 + beta) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta hbeta
    have hbase_pos : 0 < 1 + 1 / beta := by positivity
    rw [show 1 + beta = beta + 1 by ring]
    rw [Real.rpow_add hbase_pos]
    rw [Real.rpow_one]
  simpa using (hp.mul hbase).congr' heq
lemma Psi_beta_tendsto_atTop :
    Tendsto Psi_beta atTop (𝓝 (Real.exp (-1))) := by
  have hlim :
      Tendsto (fun beta : ℝ => ((1 + 1 / beta) ^ (1 + beta))⁻¹)
        atTop (𝓝 ((Real.exp 1)⁻¹)) :=
    one_add_inv_rpow_one_add_tendsto_exp.inv₀ (by positivity)
  have heq :
      (fun beta : ℝ => Psi_beta beta) =ᶠ[atTop]
        fun beta : ℝ => ((1 + 1 / beta) ^ (1 + beta))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta hbeta
    have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
    have hbase_nonneg : 0 ≤ 1 + 1 / beta := by positivity
    have hquot : beta / (1 + beta) = (1 + 1 / beta)⁻¹ := by
      field_simp [hbeta_ne, ne_of_gt (by linarith : 0 < 1 + beta)]
      ring
    unfold Psi_beta
    rw [hquot, Real.inv_rpow hbase_nonneg]
  have hinv_exp : (Real.exp 1)⁻¹ = Real.exp (-1) := by
    rw [← Real.exp_neg]
  simpa [hinv_exp] using hlim.congr' heq.symm
lemma Psi_beta_tendsto_atRight_zero :
    Tendsto Psi_beta (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero' (f := Psi_beta) (g := fun beta : ℝ => beta) ?_ ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun beta hbeta =>
      Psi_beta_nonneg (le_of_lt hbeta)
  · exact eventually_nhdsWithin_of_forall fun beta hbeta =>
      Psi_beta_le_self (le_of_lt hbeta)
  · exact
      (tendsto_id :
        Tendsto (fun beta : ℝ => beta) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
        nhdsWithin_le_nhds
/-- Direct scalar form of Paper2 Lemma 2.5, without going through the
theorem-shaped `Prop` wrapper. -/
theorem Lemma_2_5_direct
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hvden_pos : 0 < 1 + v := by linarith
  have hweights : 1 / (1 + beta) + beta / (1 + beta) = 1 := by
    field_simp [ne_of_gt hden_pos]
  have hgm :=
    Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 / (1 + beta) by positivity)
      (show 0 ≤ beta / (1 + beta) by positivity)
      (mul_nonneg hbeta.le hv.le)
      (show 0 ≤ (1 : ℝ) by norm_num)
      hweights
      (p₁ := beta * v) (p₂ := 1)
  have hgm' :
      (beta * v) ^ (1 / (1 + beta)) ≤ beta * (1 + v) / (1 + beta) := by
    calc
      (beta * v) ^ (1 / (1 + beta))
          ≤ beta / (beta + 1) + (beta + 1)⁻¹ * (beta * v) := by
            simpa [Real.one_rpow, one_div, add_comm] using hgm
      _ = beta * (1 + v) / (1 + beta) := by
            field_simp [ne_of_gt hden_pos]
            ring
  have hpow :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg hbeta.le hv.le) _)
      hgm' (show 0 ≤ 1 + beta by linarith)
  have hleft_eq :
      ((beta * v) ^ (1 / (1 + beta))) ^ (1 + beta) = beta * v := by
    rw [← Real.rpow_mul (mul_nonneg hbeta.le hv.le)]
    have hprod : 1 / (1 + beta) * (1 + beta) = 1 := by
      field_simp [ne_of_gt hden_pos]
    rw [hprod, Real.rpow_one]
  have hrhs_eq :
      (beta * (1 + v) / (1 + beta)) ^ (1 + beta) =
        Psi_beta beta * (1 + v) ^ (1 + beta) := by
    have hbase : beta * (1 + v) / (1 + beta) = (beta / (1 + beta)) * (1 + v) := by
      ring
    rw [hbase]
    rw [Real.mul_rpow (div_nonneg hbeta.le hden_pos.le) hvden_pos.le]
    rfl
  have hmain : beta * v ≤ Psi_beta beta * (1 + v) ^ (1 + beta) := by
    rw [hleft_eq, hrhs_eq] at hpow
    exact hpow
  have hden_rpow_pos : 0 < (1 + v) ^ (1 + beta) :=
    Real.rpow_pos_of_pos hvden_pos _
  exact (div_le_iff₀ hden_rpow_pos).mpr hmain
end
end Chemotaxis.Paper2
end

open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis

theorem solution :
    (∀ beta v : ℝ, 0 < beta → 0 < v →
      beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta) ∧
    (∀ beta : ℝ, 0 < beta →
      beta * (1 / beta) / (1 + 1 / beta) ^ (1 + beta) =
        Psi_beta beta) ∧
    StrictMonoOn Psi_beta (Set.Ioi (0 : ℝ)) ∧
    Tendsto Psi_beta (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto Psi_beta atTop (𝓝 (Real.exp (-1))) := by
  exact ⟨
    (fun beta v hbeta hv => Lemma_2_5_direct hbeta hv),
    fun beta hbeta => Chemotaxis.Paper2.Psi_beta_eq_at_inv hbeta,
    Psi_beta_strictMonoOn_Ioi, Psi_beta_tendsto_atRight_zero,
    Psi_beta_tendsto_atTop⟩
