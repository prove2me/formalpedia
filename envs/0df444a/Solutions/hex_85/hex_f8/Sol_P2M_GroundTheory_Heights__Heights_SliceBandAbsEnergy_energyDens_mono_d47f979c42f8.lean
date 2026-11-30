-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_energyDens_mono_d47f979c42f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:47:08.827859+00:00
-- url     : https://prove2.me/submissions/57f0eda6-fcff-4560-9beb-c74647f20090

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
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_ff.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_analyticAt_sheet_3053da288b28
import Theorems.hex_fe.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_chartDens_energy_9946afa6fa29
import Theorems.hex_5c.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_linEval_eq_one_74b6c19cd173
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
open Classical
namespace GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
theorem _root_.solution (hNN : LogNormEnergyDensNonneg.Statement) (h : HermNorm n)
    {J : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ : Fin n → ℂ} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
    {f₁ f₂ : (Fin n → ℂ) → ℝ} (hf : ∀ x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1}), f₁ x ≤ f₂ x)
    {y : Fin (e + 1) → ℂ} (hfin : (fibre (J ⊔ Ideal.span {linForm ℓ - 1}) A y).Finite) :
    chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A f₁
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => f₁ x * Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x)) y ≤
    chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A f₂
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => f₂ x * Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x)) y := by
  rw [SliceBandEnergy.chartDens_energy h f₁ hfin, SliceBandEnergy.chartDens_energy h f₂ hfin]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Set.Finite.mem_toFinset] at hx
  split_ifs with hs
  · obtain ⟨U, hU, hxU, hd, hsx, -⟩ := hs.choose_spec
    have han := FormIntegralPositivity.analyticAt_sheet hs.choose_spec
    rw [hx.2] at han hsx
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := SliceBandEnergy.linEval_eq_one hx.1
      simp [linEval] at this
    have hG := hNN n e h hs.choose y ((fun x => Real.log (h.dualNorm x)) ∘ hs.choose) han
      (by rw [hsx]; exact hx0)
    exact mul_le_mul_of_nonneg_right (hf x hx.1) hG
  · exact le_rfl
end GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
