-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_Convergence_proof_691af8b7568f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:10.269507+00:00
-- url     : https://prove2.me/submissions/03093116-af49-493f-9497-45d14df867f5

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_37.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Convergence
import Theorems.hex_1d.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_rpow_third_le_94d9bc54e267
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_ea.hex_42.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_mixedProduct_isPotential_d098556f69ae
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5
import Theorems.hex_90.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ell_anti_7cd2c6ef86ff
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace Convergence
theorem _root_.solution (hW : WeightCocycle.Statement) : Convergence.Statement := by
  intro X _ _ _ _ _ D A F a a₀ δ Λ M CE L₀ ha hδ hL hM hCE hTV
  obtain ⟨C', ℓ₁, hT⟩ := TelescopingFamily.proof D A F Λ
  refine ⟨(D + 1) * (C' ^ 2 * M + 2 * |C'| * M + |C'| * CE) / δ, max (max L₀ ℓ₁) (Real.exp 1),
    fun x hx t t' ht' htt hl => ?_⟩
  have hl0 : L₀ ≤ ell t := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hl1 : ℓ₁ ≤ ell t := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hle : Real.exp 1 ≤ ell t := (le_max_right _ _).trans hl
  have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hℓ0 : 0 < ell t := by linarith
  have ht : 0 < t := ht'.trans_le htt
  have hA : F.Admissible t := ⟨ht, fun i => (hL i).trans hl0⟩
  have hA' : F.Admissible t' := ⟨ht', fun i => ((hL i).trans hl0).trans (ell_anti ht' htt)⟩
  have hc : ∑ i, |x (some i)| ≤ Λ := by
    refine le_trans ?_ hx
    rw [Fintype.sum_option]
    linarith [abs_nonneg (x none)]
  have hu0 : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht.le _
  have hL1 : 1 ≤ Real.log (ell t) := by
    have := Real.log_le_log (Real.exp_pos 1) hle
    rwa [Real.log_exp] at this
  obtain ⟨aN, haN⟩ : ∃ aN : ℝ,
      aN = |C'| * t ^ (1 / 3 : ℝ) + C' ^ 2 * (Real.log (ell t) / ell t) := ⟨_, rfl⟩
  have haN0 : 0 ≤ aN := by
    rw [haN]
    have : 0 ≤ Real.log (ell t) / ell t := div_nonneg (by linarith) hℓ0.le
    positivity
  obtain ⟨f, hf⟩ : ∃ f : X → ℝ, f = fun p => F.coefWeight x t p - F.coefWeight x t' p := ⟨_, rfl⟩
  have hfeq : ∀ p, f p = ∑ i, x (some i) * ((F.sys i).ph t p - (F.sys i).ph t' p) := by
    intro p
    simp only [hf, Family.coefWeight, mul_sub, Finset.sum_sub_distrib]
  have hnear : ∀ p ∈ F.Yo, F.r p ≤ ell t → |f p| ≤ aN := by
    intro p hp hr
    rw [hfeq]
    refine ((hT (fun i => x (some i)) hc t t' ht' htt hl1 p hp).1 hr).trans ?_
    have hCu : C' * t ^ (1 / 3 : ℝ) ≤ |C'| * t ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self C') hu0
    have e : C' * (t ^ (1 / 3 : ℝ) + errE C' t) =
        C' * t ^ (1 / 3 : ℝ) + C' ^ 2 * (Real.log (ell t) / ell t) := by
      rw [errE]
      ring
    rw [e, haN]
    linarith
  have hfar : ∀ p ∈ F.Yo, ell t < F.r p → |f p| ≤ |C'| * Real.log (F.r p) := by
    intro p hp hr
    rw [hfeq]
    refine ((hT (fun i => x (some i)) hc t t' ht' htt hl1 p hp).2 hr).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self C') (Real.log_nonneg (by linarith))
  have hfc : Continuous f := by
    rw [hf]
    refine Continuous.sub ?_ ?_ <;>
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    · exact ReciprocityTheory.AnForm.M.PLAux.smooth_continuous ((F.sys i).smooth t ht (hA.2 i))
    · exact ReciprocityTheory.AnForm.M.PLAux.smooth_continuous ((F.sys i).smooth t' ht' (hA'.2 i))
  have hterm : ∀ k ∈ Finset.range (D + 1), |mInt A (F.mixedProduct a x t t' k) f| ≤
      aN * M + |C'| * (CE * Real.log (ell t) ^ (D + 1) / ell t) := by
    intro k hk
    have hkD : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hΦ := F.mixedProduct_isPotential ha x hA hA' k
    exact ConvergenceSigned.proof A _ hΦ F.Yo F.r M CE (hTV x hx t t' ht' htt hl0 k hkD) f
      hfc.measurable (ReciprocityTheory.AnForm.M.mIntegrableCont A _ hΦ f hfc) aN |C'| (ell t) haN0
      (abs_nonneg _) hle hnear hfar
  have hsum := hW D A F a ha x t t' hA hA'
  rw [← hf] at hsum
  have hdiff : F.arithSelfInt a a₀ δ x t - F.arithSelfInt a a₀ δ x t' =
      (∑ k ∈ Finset.range (D + 1), mInt A (F.mixedProduct a x t t' k) f) / δ := by
    rw [← hsum]
    unfold Family.arithSelfInt
    ring
  rw [hdiff, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
  have hP : 0 ≤ Real.log (ell t) / ell t := div_nonneg (by linarith) hℓ0.le
  have hQ : 0 ≤ Real.log (ell t) ^ (D + 1) / ell t := by positivity
  have hu2 := rpow_third_le ht hle (D + 1)
  have hC0 : 0 ≤ |C'| := abs_nonneg C'
  have key : aN * M + |C'| * (CE * Real.log (ell t) ^ (D + 1) / ell t) ≤
      (C' ^ 2 * M + 2 * |C'| * M + |C'| * CE) *
        (Real.log (ell t) / ell t + Real.log (ell t) ^ (D + 1) / ell t) := by
    rw [haN, mul_div_assoc CE]
    nlinarith [mul_nonneg (mul_nonneg hC0 hM) (sub_nonneg.2 hu2), mul_nonneg (sq_nonneg C') hM,
      mul_nonneg (mul_nonneg (sq_nonneg C') hM) hQ, mul_nonneg (mul_nonneg hC0 hM) hP,
      mul_nonneg (mul_nonneg hC0 hCE) hP, mul_nonneg (mul_nonneg hC0 hM) hQ]
  have e2 : convRate D ((D + 1) * (C' ^ 2 * M + 2 * |C'| * M + |C'| * CE) / δ) t * δ =
      (D + 1) * ((C' ^ 2 * M + 2 * |C'| * M + |C'| * CE) *
        (Real.log (ell t) / ell t + Real.log (ell t) ^ (D + 1) / ell t)) := by
    unfold convRate
    field_simp
  rw [e2]
  calc |∑ k ∈ Finset.range (D + 1), mInt A (F.mixedProduct a x t t' k) f|
      ≤ ∑ k ∈ Finset.range (D + 1), |mInt A (F.mixedProduct a x t t' k) f| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (D + 1),
          (aN * M + |C'| * (CE * Real.log (ell t) ^ (D + 1) / ell t)) :=
        Finset.sum_le_sum hterm
    _ = (D + 1) * (aN * M + |C'| * (CE * Real.log (ell t) ^ (D + 1) / ell t)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
end Convergence
end GroundTheory.Heights₂.Heights.AnalyticLimit
