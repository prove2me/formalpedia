-- Prove2me | solution 1 for MultiProjectiveCoordinates.supMet_combLine_le_pow_mul_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:59.380344+00:00
-- url     : https://prove2.me/submissions/44b3fb15-ccb6-4ef4-af20-1b0813d04ad8

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_7d.hex_27.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_SupMetricCombinationBound
import Theorems.hex_67.hex_2f.Thm_MultiProjectiveCoordinates_supMet_pos_log
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open MultiProjectiveCoordinates
namespace MultiProjectiveCoordinates
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (R : RootModel Ψ N) (lam : Wt Ψ N) (n' : Option (Ψ × Fin N) → ℤ) (p : ℕ) [Fact p.Prime] (z : (Σ k, R.ι k) → PadicAlgCl p) (rec : Ψ × Fin N → ℝ) (θ : ℝ), (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (∀ j, (n' j : ℝ) = R.coef lam 0 j) → (∀ r, 0 < rec r) → (∀ r, |Real.log (supMet (R.xdeg r) z) - Real.log (rec r)| ≤ θ * Real.log p) → supMet (combLine (R.line 1) n').a z ≤ (p : ℝ) ^ (θ * l1 lam) * ∏ r, rec r ^ n' (some r) := by
  intro Ψ _ N R lam n' p _ z rc θ hz hn hrc hθ
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h0 : n' none = 0 := by
    have := hn none
    simp only [RootModel.coef, zero_div] at this
    exact_mod_cast this
  have h1 : ∀ r, (n' (some r) : ℝ) = -lam r.1 r.2 := fun r => hn (some r)
  have ha : ∀ k, (((combLine (R.line 1) n').a k : ℤ) : ℝ) = ∑ r, (n' (some r) : ℝ) * (R.xdeg r k : ℝ) := by
    intro k
    have : (combLine (R.line 1) n').a k = ∑ r, n' (some r) * R.xdeg r k := by
      show (∑ j, n' j • (R.line 1 j).a) k = _
      rw [Finset.sum_apply, Fintype.sum_option, h0]
      simp [RootModel.line, R.x_deg]
    rw [this]
    push_cast
    rfl
  obtain ⟨hpos, hlog⟩ := supMet_pos_log z hz (combLine (R.line 1) n').a
  have hlog2 : Real.log (supMet (combLine (R.line 1) n').a z) =
      ∑ r, (n' (some r) : ℝ) * Real.log (supMet (R.xdeg r) z) := by
    rw [hlog]
    simp only [ha, (supMet_pos_log z hz _).2, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
  have hprod : 0 < ∏ r, rc r ^ n' (some r) := Finset.prod_pos fun r _ => zpow_pos (hrc r) _
  have hpw : 0 < (p : ℝ) ^ (θ * l1 lam) := Real.rpow_pos_of_pos hp _
  rw [← Real.log_le_log_iff hpos (mul_pos hpw hprod), Real.log_mul hpw.ne' hprod.ne', Real.log_rpow hp,
    Real.log_prod fun r _ => (zpow_pos (hrc r) _).ne', hlog2]
  have hl : l1 lam = ∑ r : Ψ × Fin N, |lam r.1 r.2| := by
    unfold l1
    rw [Fintype.sum_prod_type]
  rw [hl, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Real.log_zpow, h1 r]
  have h2 := hθ r
  have h3 : -lam r.1 r.2 * (Real.log (supMet (R.xdeg r) z) - Real.log (rc r)) ≤
      |lam r.1 r.2| * (θ * Real.log p) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  nlinarith [h3]
end MultiProjectiveCoordinates
