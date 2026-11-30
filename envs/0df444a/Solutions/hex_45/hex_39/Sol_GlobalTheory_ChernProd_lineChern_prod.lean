-- Prove2me | solution 1 for GlobalTheory.ChernProd.lineChern_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:15:36.413065+00:00
-- url     : https://prove2.me/submissions/8f6d890b-83e4-4880-8874-30371abe3a2f

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSum
import Theorems.hex_c2.hex_6f.Thm_GlobalTheory_ChernProd_lineChern_eq_neg_ddc_log
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_2c.hex_2c.Thm_GlobalTheory_leviForm_congr
import Theorems.hex_5f.hex_c1.Thm_GlobalTheory_leviForm_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.ChernProd
namespace GlobalTheory.ChernProd
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
    (T : Type) [Fintype T] (f : T → E → ℝ) (y : E),
    (∀ τ, ContDiffAt ℝ 2 (f τ) y) → (∀ τ, 0 < f τ y) → ∀ ξ η,
      lineChern (fun x => ∏ τ, f τ x) y ξ η = ∑ τ, lineChern (f τ) y ξ η := by
  intro E _ _ _ _ T _ f y hf hpos ξ η
  have hP : ContDiffAt ℝ 2 (fun x => ∏ τ, f τ x) y :=
    contDiffAt_prod fun τ _ => hf τ
  have hP0 : 0 < ∏ τ, f τ y := Finset.prod_pos fun τ _ => hpos τ
  rw [lineChern_eq_neg_ddc_log hP hP0]
  simp only [fun τ => lineChern_eq_neg_ddc_log (hf τ) (hpos τ) ξ η]
  have hev : ∀ᶠ x in nhds y, ∀ τ, 0 < f τ x :=
    Filter.eventually_all.2 fun τ => (hf τ).continuousAt.eventually (lt_mem_nhds (hpos τ))
  have hcongr : (fun x => Real.log (∏ τ, f τ x)) =ᶠ[nhds y] fun x => ∑ τ, Real.log (f τ x) :=
    hev.mono fun x hx => Real.log_prod fun τ _ => (hx τ).ne'
  have hl : ∀ τ ∈ (Finset.univ : Finset T), ContDiffAt ℝ 2 (fun x => Real.log (f τ x)) y :=
    fun τ _ => (hf τ).log (hpos τ).ne'
  simp only [ddc, leviForm_congr hcongr, leviForm_sum hl]
  simp [Finset.mul_sum, ContinuousLinearMap.sum_apply]
end GlobalTheory.ChernProd
