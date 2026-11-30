-- Prove2me | solution 1 for PositivityTheory.Xgp.thma_alg.int_to_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:59:09.544852+00:00
-- url     : https://prove2.me/submissions/c82dfb3a-c063-44d7-bcbe-ef0c480881ea

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_41.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_SymExp
import Definitions.hex_1f.hex_96.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XThmaAlg
import Theorems.hex_2e.hex_70.Thm_PositivityTheory_Xgp_thma_alg_eval_mixPoly
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.thma_alg
namespace PositivityTheory.Xgp.thma_alg
theorem _root_.solution {σ : Type} [Fintype σ] (n m : ℕ) (a : (Fin n → σ) → ℝ) (b : (Fin m → σ) → ℝ) (k l : ℕ)
    (e : σ → ℝ) (a₀ : σ) (t : ℝ)
    (h : ∀ z : σ → ℤ, z a₀ = 0 → polar n a (mix k e fun x => (z x : ℝ)) = t * polar m b (mix l e fun x => (z x : ℝ)))
    (c : σ → ℝ) (hc : c a₀ = 0) : polar n a (mix k e c) = t * polar m b (mix l e c) := by
  classical
  have key : mixPoly n a k e a₀ = C t * mixPoly m b l e a₀ := by
    refine MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℝ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) ?_
    intro x hx
    choose z hz using fun i => hx i (Set.mem_univ i)
    have hx' : x = fun i => (z i : ℝ) := funext fun i => (hz i).symm
    subst hx'
    rw [map_mul, eval_C, eval_mixPoly, eval_mixPoly]
    have h' := h (fun i => if i = a₀ then 0 else z i) (by simp)
    have hf : (fun x => if x = a₀ then (0 : ℝ) else (z x : ℝ)) =
        fun x => (((if x = a₀ then 0 else z x : ℤ)) : ℝ) := by
      funext i
      split_ifs <;> simp
    simpa only [hf] using h'
  have h' := congrArg (MvPolynomial.eval c) key
  rw [map_mul, eval_C, eval_mixPoly, eval_mixPoly] at h'
  have hc' : (fun x => if x = a₀ then (0 : ℝ) else c x) = c := by
    funext x
    split_ifs with hx
    · rw [hx, hc]
    · rfl
  simpa only [hc'] using h'
end PositivityTheory.Xgp.thma_alg
