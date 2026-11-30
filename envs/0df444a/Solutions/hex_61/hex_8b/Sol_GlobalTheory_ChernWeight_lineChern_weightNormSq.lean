-- Prove2me | solution 1 for GlobalTheory.ChernWeight.lineChern_weightNormSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:42.010149+00:00
-- url     : https://prove2.me/submissions/f15da480-aec6-4e73-927b-2b806502b123

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Theorems.hex_cb.hex_ae.Thm_GlobalTheory_ChernWeight_lineGram_pos
import Theorems.hex_90.hex_e4.Thm_GlobalTheory_ChernWeight_lineGram_smooth
import Theorems.hex_d9.hex_98.Thm_GlobalTheory_ChernWeight_sum_reindex
import Theorems.hex_a0.hex_a8.Thm_GlobalTheory_HermFrame_chernOne_line
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_2c.hex_2c.Thm_GlobalTheory_leviForm_congr
import Theorems.hex_61.hex_3c.Thm_GlobalTheory_leviForm_const_mul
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
open Filter Topology
open GlobalTheory GlobalTheory.ChernWeight
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.ChernWeight
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y, (∀ i ξ η, curv (lineGram H π A i) y ξ η () () =
      curvDiag H π e i y ξ η - ∑ l ∈ Finset.Ioi i, thetaSq H π e l i y ξ η
        + ∑ l ∈ Finset.Iio i, thetaSq H π e i l y ξ η) →
    ∀ (lam : Fin n → ℝ) ξ η, lineChern (weightNormSq H π A lam) y ξ η =
      vertForm H π e lam y ξ η + horizForm H π e lam y ξ η := by
  intro E _ _ _ _ _ ι _ n U H Y π A e hH hA he y hy hcurv lam ξ η
  have hnY : Y ∈ 𝓝 y := hA.isOpen.mem_nhds hy
  have hp := fun i => lineGram_pos hH hA hy i
  have hfs := lineGram_smooth hH hA hy
  have hW : ContDiffAt ℝ 2 (weightNormSq H π A lam) y := by
    show ContDiffAt ℝ 2 (fun x => ∏ i, (lineGram H π A i x () ()).re ^ (-lam i)) y
    exact contDiffAt_prod fun i _ => (hfs i).rpow_const_of_ne (hp i).1.ne'
  have hW0 : weightNormSq H π A lam y ≠ 0 :=
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp i).1 _).ne'
  have hlog : (fun x => Real.log (weightNormSq H π A lam x)) =ᶠ[𝓝 y]
      fun x => ∑ i, -lam i * Real.log ((lineGram H π A i x () ()).re) := by
    filter_upwards [hnY] with x hx
    rw [weightNormSq, Real.log_prod fun i _ =>
      (Real.rpow_pos_of_pos (lineGram_pos hH hA hx i).1 _).ne']
    exact Finset.sum_congr rfl fun i _ => Real.log_rpow (lineGram_pos hH hA hx i).1 _
  have hlogs : ∀ i, ContDiffAt ℝ 2 (fun x => Real.log ((lineGram H π A i x () ()).re)) y :=
    fun i => (hfs i).log (hp i).1.ne'
  have hlev : leviForm (fun x => Real.log (weightNormSq H π A lam x)) y ξ η =
      ∑ i, ((-lam i : ℝ) : ℂ) * leviForm (fun x => Real.log ((lineGram H π A i x () ()).re)) y ξ η := by
    rw [leviForm_congr hlog, leviForm_sum fun i _ => contDiffAt_const.mul (hlogs i),
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [leviForm_const_mul _ (hlogs i)]; rfl
  have hcv : ∀ i, leviForm (fun x => Real.log ((lineGram H π A i x () ()).re)) y ξ η =
      -curv (lineGram H π A i) y ξ η () () := fun i => by
    rw [curv_line (hfs i) (hp i).1.ne'
      (Filter.mem_of_superset hnY fun x hx => (lineGram_pos hH hA hx i).2) ξ η () (), neg_neg]
  have hlc : lineChern (weightNormSq H π A lam) y ξ η =
      -ddc (fun x => Real.log (weightNormSq H π A lam x)) y ξ η :=
    chernOne_line hW hW0 (Filter.Eventually.of_forall fun x => rfl) ξ η
  rw [hlc, ddc, hlev]
  simp only [hcv, hcurv]
  exact sum_reindex kappa lam (fun i => curvDiag H π e i y ξ η) (fun l i => thetaSq H π e l i y ξ η)
end GlobalTheory.ChernWeight
