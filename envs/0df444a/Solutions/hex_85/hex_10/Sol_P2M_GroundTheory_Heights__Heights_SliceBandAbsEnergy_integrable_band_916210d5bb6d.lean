-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_integrable_band_916210d5bb6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:54.372142+00:00
-- url     : https://prove2.me/submissions/d3bdb31b-31e4-47a5-b44c-7b64bd38e82a

import Mathlib
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceTubeBandAbsEnergy
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_8f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandAbsEnergy
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_73.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_integrable_chartDens_74489d6b3096
import Theorems.hex_5c.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_linEval_eq_one_74b6c19cd173
import Theorems.hex_8e.hex_08.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_weight_bound_2a7468e5021e
import Theorems.hex_62.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_continuous_dualNorm_d0655469d688
import Theorems.hex_2c.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_isCompact_sublevel_b5ec35a73f83
import Theorems.hex_62.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_measurable_f92e47842fbb
import Theorems.hex_51.hex_23.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_slice_70443648dabb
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
variable {n e : ℕ}
namespace GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
theorem _root_.solution (hLI : LogIntegrable.Statement) (h : HermNorm n)
    {J : Ideal (MvPolynomial (Fin n) ℂ)} {u ℓ : Fin n → ℂ} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
    (hprime : (J ⊔ Ideal.span {linForm ℓ - 1}).IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ (J ⊔ Ideal.span {linForm ℓ - 1})) = (e + 1 : ℕ))
    (hAp : IsFiniteProjection (J ⊔ Ideal.span {linForm ℓ - 1}) A)
    (huS : linForm u ∉ J ⊔ Ideal.span {linForm ℓ - 1}) (a b : ℝ) :
    Integrable (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A
        (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
          {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x)
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x))) ∧
    Integrable (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A
        (fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| *
          {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b}.indicator (fun _ => 1) x *
            Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x))) := by
  have hsm := smoothNear_log_dualNorm_slice h J ℓ
  have hΦ : ∀ k, SmoothNear (zeroSet (J ⊔ Ideal.span {linForm ℓ - 1}))
      (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) (fun (_ : Fin e) x => Real.log (h.dualNorm x)) k) := by
    intro k
    refine Fin.cases ?_ (fun _ => hsm) k
    obtain ⟨U, hU, hSU, hT⟩ := hsm
    exact ⟨U, hU, hSU, (hT.pow 2).div_const 2⟩
  have hω : ∀ k : Fin (e + 1), SmoothNear (zeroSet (J ⊔ Ideal.span {linForm ℓ - 1}))
      ((fun _ x => Real.log (h.dualNorm x)) k) := fun _ => hsm
  set c : ℂ := ((Real.exp 1 : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast (Real.exp_pos 1).ne'
  have hℓ1 : linForm ℓ - 1 ∈ J ⊔ Ideal.span {linForm ℓ - 1} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hcS : linForm (fun j => c * ℓ j) ∉ J ⊔ Ideal.span {linForm ℓ - 1} := by
    intro hmem
    have h1 : linForm (fun j => c * ℓ j) = C c * linForm ℓ := by
      simp [linForm, Finset.mul_sum, mul_assoc]
    have h2 : (C c : MvPolynomial (Fin n) ℂ) ∈ J ⊔ Ideal.span {linForm ℓ - 1} := by
      have := Ideal.sub_mem _ hmem (Ideal.mul_mem_left _ (C c) hℓ1)
      rwa [h1, ← mul_sub, sub_sub_cancel, mul_one] at this
    exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 ((Ne.isUnit hc0).map C))
  obtain ⟨R, hR⟩ := (SliceCut.isCompact_sublevel h (Real.exp b)).isBounded.subset_closedBall 0
  set B : Set (Fin n → ℂ) := {y | a ≤ Real.log (h.dualNorm y) ∧ Real.log (h.dualNorm y) ≤ b} with hBdef
  have key : ∀ x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1}), x ∈ B →
      (Metric.closedBall 0 R).indicator (fun x => Real.log ‖linEval (fun j => c * ℓ j) x‖) x = 1 ∧
        (Metric.closedBall 0 R).indicator (fun x => Real.log ‖linEval u x‖) x = Real.log ‖linEval u x‖ ∧
        |Real.log (h.dualNorm x)| ≤ |a| + |b| := by
    intro x hx hxB
    have hball : x ∈ Metric.closedBall (0 : Fin n → ℂ) R := by
      refine hR ?_
      show h.dualNorm x ≤ Real.exp b
      have hnn : 0 ≤ h.dualNorm x := Real.sqrt_nonneg _
      rcases hnn.eq_or_lt with h0 | h0
      · rw [← h0]; exact (Real.exp_pos b).le
      · exact (Real.log_le_iff_le_exp h0).mp hxB.2
    refine ⟨?_, Set.indicator_of_mem hball _, abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [Set.indicator_of_mem hball]
      have hl : linEval (fun j => c * ℓ j) x = c * linEval ℓ x := by
        simp [linEval, Finset.mul_sum, mul_assoc]
      rw [hl, SliceBandEnergy.linEval_eq_one hx, mul_one, hc, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos 1), Real.log_exp]
    · linarith [neg_abs_le a, abs_nonneg b, hxB.1]
    · linarith [le_abs_self b, abs_nonneg a, hxB.2]
  set f₁ := (Metric.closedBall (0 : Fin n → ℂ) R).indicator
    (fun x => Real.log ‖linEval (fun j => c * ℓ j) x‖) with hf₁
  set f₂ := (Metric.closedBall (0 : Fin n → ℂ) R).indicator (fun x => Real.log ‖linEval u x‖) with hf₂
  have hTm : Measurable fun x : Fin n → ℂ => Real.log (h.dualNorm x) :=
    Real.measurable_log.comp (SliceCut.continuous_dualNorm h).measurable
  have hLm : Measurable fun x : Fin n → ℂ => Real.log ‖linEval u x‖ := by
    refine Real.measurable_log.comp (Continuous.measurable ?_)
    unfold linEval
    fun_prop
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const hTm).inter (measurableSet_le hTm measurable_const)
  have hgam : Measurable fun x => |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| :=
    continuous_abs.measurable.comp (hTm.sub hLm)
  have hIm : Measurable (B.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hBm
  have hK2 : 0 ≤ (1 + 1) * (|a| + |b| + 1) ^ 2 := by positivity
  have hb3 : ∀ x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1}),
      |(|Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| * B.indicator (fun _ => 1) x)| ≤
        (1 + 1) * (|a| + |b| + 1) ^ 2 * |f₁ x| + (1 + 1) * (|a| + |b| + 1) ^ 2 * |f₂ x| := by
    intro x hx
    by_cases hxB : x ∈ B
    · obtain ⟨e1, e2, hTx⟩ := key x hx hxB
      rw [e1, e2, abs_one, mul_one, Set.indicator_of_mem hxB, mul_one, abs_abs]
      have := (SliceBandEnergy.weight_bound (v := 1) (M := 1) (L := Real.log ‖linEval u x‖) hTx (by norm_num)).1
      rwa [abs_one, mul_one] at this
    · rw [Set.indicator_of_notMem hxB, mul_zero, abs_zero]
      exact add_nonneg (mul_nonneg hK2 (abs_nonneg _)) (mul_nonneg hK2 (abs_nonneg _))
  have hb4 : ∀ x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1}),
      |(|Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| * B.indicator (fun _ => 1) x *
          Real.log (h.dualNorm x))| ≤
        (1 + 1) * (|a| + |b| + 1) ^ 2 * |f₁ x| + (1 + 1) * (|a| + |b| + 1) ^ 2 * |f₂ x| := by
    intro x hx
    by_cases hxB : x ∈ B
    · obtain ⟨e1, e2, hTx⟩ := key x hx hxB
      rw [e1, e2, abs_one, mul_one, Set.indicator_of_mem hxB, mul_one, abs_mul, abs_abs]
      have := (SliceBandEnergy.weight_bound (v := 1) (M := 1) (L := Real.log ‖linEval u x‖) hTx (by norm_num)).2
      rwa [abs_one, mul_one] at this
    · rw [Set.indicator_of_notMem hxB, mul_zero, zero_mul, abs_zero]
      exact add_nonneg (mul_nonneg hK2 (abs_nonneg _)) (mul_nonneg hK2 (abs_nonneg _))
  exact ⟨SliceBandEnergy.integrable_chartDens hprime hdim hAp f₁ f₂ (hgam.mul hIm) hΦ hb3
      (hLI n (e + 1) _ _ _ _ R hprime hdim hAp hcS hΦ) (hLI n (e + 1) _ _ _ _ R hprime hdim hAp huS hΦ),
    SliceBandEnergy.integrable_chartDens hprime hdim hAp f₁ f₂ ((hgam.mul hIm).mul hTm) hω hb4
      (hLI n (e + 1) _ _ _ _ R hprime hdim hAp hcS hω) (hLI n (e + 1) _ _ _ _ R hprime hdim hAp huS hω)⟩
end GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
