-- Prove2me | solution 1 for PositivityTheory.Xgp.W.chartMono_eDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:52:35.643625+00:00
-- url     : https://prove2.me/submissions/0f2aff55-a20f-4ece-8e29-679329eea296

import Mathlib
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Definitions.hex_76.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagFrame
import Theorems.hex_20.hex_74.Thm_P2M_PositivityTheory_Xgp_W_zpow_sum__9a57b1ec8eea
import Theorems.hex_81.hex_44.Thm_PositivityTheory_Xgp_W_prod_xi_pair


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
theorem _root_.solution {z : (Σ k, ι k) → L} {c : ∀ k, ι k} (hc : ∀ k, z ⟨k, c k⟩ ≠ 0) (τ : Ψ) (a : Fin N) (k₀ : K) :
    chartMono z c (eDeg M τ a k₀) * (z ⟨k₀, c k₀⟩ ^ 2 * ∏ i, chartMono z c (M.dy (τ, i)) ^ xiCoef τ a (τ, i)) = 1 := by
  rw [← prod_xi_pair τ a fun p => chartMono z c (M.dy p)]
  have e1 : ∏ p, chartMono z c (M.dy p) ^ xiCoef τ a p = ∏ k, z ⟨k, c k⟩ ^ ∑ p, xiCoef τ a p * M.dy p k := by
    simp only [chartMono, ← Finset.prod_zpow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [zpow_sum' _ (hc k)]
    exact Finset.prod_congr rfl fun p _ => by rw [← _root_.zpow_mul, mul_comm]
  have e2 : z ⟨k₀, c k₀⟩ ^ 2 = ∏ k, z ⟨k, c k⟩ ^ (if k = k₀ then (2 : ℤ) else 0) := by
    rw [Finset.prod_eq_single k₀ (fun k _ h => by rw [if_neg h, zpow_zero]) (by simp), if_pos rfl, zpow_ofNat]
  rw [e1, e2, chartMono, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [← zpow_add₀ (hc k), ← zpow_add₀ (hc k), eDeg]
  rw [show -(∑ p, xiCoef τ a p * M.dy p k) - (if k = k₀ then 2 else 0) + ((if k = k₀ then 2 else 0) +
    ∑ p, xiCoef τ a p * M.dy p k) = 0 by ring, zpow_zero]
end PositivityTheory.Xgp.W
