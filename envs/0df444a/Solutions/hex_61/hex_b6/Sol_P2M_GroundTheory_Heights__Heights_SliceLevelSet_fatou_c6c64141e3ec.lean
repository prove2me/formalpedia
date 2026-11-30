-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceLevelSet_fatou_c6c64141e3ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:52:09.456128+00:00
-- url     : https://prove2.me/submissions/a81c04fb-1ba4-4f82-9c19-ab76b060ed8d

import Mathlib
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_ea.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet
import Theorems.hex_5c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_sheetSum_abs_nonneg_f094eb38d4bd
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_1e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_sheetSum_eq_sum_7191afe3cbd4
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLevelSet
namespace GroundTheory.Heights₂.Heights.SliceLevelSet
theorem _root_.solution {n d : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (hfin : ∀ y, (fibre I A y).Finite)
    (K : (Fin n → ℂ) → ((Fin d → ℂ) → Fin n → ℂ) → (Fin d → ℂ) → ℝ) (T : (Fin n → ℂ) → ℝ)
    (w : ℕ → ℝ → ℝ) (a : ℝ → ℝ) (hw : ∀ r, Tendsto (fun k => w k r) atTop (𝓝 (a r))) {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ k, Integrable (fun y => sheetSum I A (fun x s => |w k (T x) * K x s y|) y))
    (hle : ∀ k, (∫ y, sheetSum I A (fun x s => |w k (T x) * K x s y|) y) ≤ C) :
    Integrable (fun y => sheetSum I A (fun x s => |a (T x) * K x s y|) y) ∧
      (∫ y, sheetSum I A (fun x s => |a (T x) * K x s y|) y) ≤ C := by
  classical
  set S : ℕ → (Fin d → ℂ) → ℝ := fun k y => sheetSum I A (fun x s => |w k (T x) * K x s y|) y with hS
  set S' : (Fin d → ℂ) → ℝ := fun y => sheetSum I A (fun x s => |a (T x) * K x s y|) y with hS'
  have hlim : ∀ y, Tendsto (fun k => S k y) atTop (𝓝 (S' y)) := by
    intro y
    simp only [hS, hS', CutOffDominated.sheetSum_eq_sum _ (hfin y)]
    refine tendsto_finsetSum _ fun x _ => ?_
    by_cases hx : ∃ s, IsSheetAt I A x s
    · simp only [dif_pos hx]
      exact ((hw _).mul_const _).abs
    · simp only [dif_neg hx]
      exact tendsto_const_nhds
  have hS0 : ∀ k y, 0 ≤ S k y := fun k y => sheetSum_abs_nonneg _ y
  have hS'0 : ∀ y, 0 ≤ S' y := fun y => sheetSum_abs_nonneg _ y
  have hmeas : AEStronglyMeasurable S' volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hint k).1) (ae_of_all _ hlim)
  have hlint : ∫⁻ y, ENNReal.ofReal (S' y) ≤ ENNReal.ofReal C := by
    calc ∫⁻ y, ENNReal.ofReal (S' y) = ∫⁻ y, liminf (fun k => ENNReal.ofReal (S k y)) atTop := by
          refine lintegral_congr fun y => ?_
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hlim y)).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ y, ENNReal.ofReal (S k y)) atTop :=
          lintegral_liminf_le' fun k => (hint k).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun k => ?_))
          rw [← ofReal_integral_eq_lintegral_ofReal (hint k) (ae_of_all _ (hS0 k))]
          exact ENNReal.ofReal_le_ofReal (hle k)
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · unfold HasFiniteIntegral
    calc ∫⁻ y, ‖S' y‖ₑ = ∫⁻ y, ENNReal.ofReal (S' y) :=
          lintegral_congr fun y => Real.enorm_eq_ofReal (hS'0 y)
      _ ≤ ENNReal.ofReal C := hlint
      _ < ⊤ := ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hS'0) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal hC hlint
end GroundTheory.Heights₂.Heights.SliceLevelSet
