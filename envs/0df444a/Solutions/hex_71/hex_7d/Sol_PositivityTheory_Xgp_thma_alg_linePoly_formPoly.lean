-- Prove2me | solution 1 for PositivityTheory.Xgp.thma_alg.linePoly_formPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:24:04.046513+00:00
-- url     : https://prove2.me/submissions/af828816-5536-4cfc-b2a6-3304e6ce3da6

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_41.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_SymExp
import Definitions.hex_1f.hex_96.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XThmaAlg
import Theorems.hex_74.hex_67.Thm_PositivityTheory_Xgp_thma_alg_eval_expand
import Theorems.hex_8b.hex_44.Thm_PositivityTheory_Xgp_thma_alg_eval_linePoly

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
theorem _root_.solution {σ : Type} [Fintype σ] (D : ℕ) (b : (Fin D → σ) → ℝ)
    (hb : ∀ (π : Equiv.Perm (Fin D)) w, b (w ∘ π) = b w) (c : σ → ℝ) (e : σ → ℤ) :
    linePoly c e (formPoly D b) =
      volPoly D fun j => (1 / 2) ^ j * polar D b (mix j (fun x => (e x : ℝ)) c) := by
  apply Polynomial.funext
  intro u
  rw [eval_linePoly, eval_expand D b hb, volPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X]
  rw [show -u / 2 = 1 / 2 * -u by ring, mul_pow]
  ring
end PositivityTheory.Xgp.thma_alg
