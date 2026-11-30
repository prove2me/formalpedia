-- Prove2me | solution 1 for PositivityTheory.Xgp.W.chartMono_dy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:42:36.843158+00:00
-- url     : https://prove2.me/submissions/7a328cf8-9e72-435e-96be-dbe74b748238

import Mathlib
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Definitions.hex_76.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagFrame
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace PositivityTheory.Xgp.W
theorem _root_.solution (z : (Σ k, ι k) → L) (c : ∀ k, ι k) (p : Ψ × Fin N) :
    chartMono z c (M.dy p) = (∏ k : NonPluckerBlocks M.blk, (z ⟨k.1, c k.1⟩ ^ M.b p k)⁻¹) *
      (M.blk p).elim 1 fun k => z ⟨k, c k⟩ := by
  rw [chartMono, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => ∀ p', M.blk p' ≠ some k)]
  congr 1
  · rw [Finset.prod_subtype (p := fun k => ∀ p', M.blk p' ≠ some k) _ (by simp)]
    refine Finset.prod_congr (by congr) fun k _ => ?_
    rw [FlagModel.dy, dif_pos k.2, _root_.zpow_neg]
  · cases hp : M.blk p with
    | none =>
      refine Finset.prod_eq_one fun k hk => ?_
      rw [FlagModel.dy, dif_neg (Finset.mem_filter.1 hk).2, hp, if_neg (by simp), zpow_zero]
    | some k₁ =>
      have hk₁ : ¬ ∀ p', M.blk p' ≠ some k₁ := fun h => h p hp
      rw [Finset.prod_eq_single k₁ (fun k hk h => by
        rw [FlagModel.dy, dif_neg (Finset.mem_filter.1 hk).2, hp, if_neg (by simpa using h.symm), zpow_zero])
        (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ k₁, hk₁⟩)).elim), FlagModel.dy, dif_neg hk₁, if_pos hp,
        zpow_one]
      rfl
end PositivityTheory.Xgp.W
