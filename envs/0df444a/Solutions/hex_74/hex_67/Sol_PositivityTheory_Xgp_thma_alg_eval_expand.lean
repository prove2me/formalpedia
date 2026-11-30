-- Prove2me | solution 1 for PositivityTheory.Xgp.thma_alg.eval_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:06:16.887148+00:00
-- url     : https://prove2.me/submissions/b0d1ed8b-1f27-4faa-b1a6-9cbe5b1ed5b7

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_41.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_SymExp
import Definitions.hex_1f.hex_96.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XThmaAlg
import Theorems.hex_85.hex_96.Thm_PositivityTheory_Xgp_thma_alg_pml_apply
import Theorems.hex_ba.hex_76.Thm_PositivityTheory_Xgp_thma_alg_pml_symm
import Theorems.hex_e5.hex_6a.Thm_PositivityTheory_Xgp_thma_alg_eval_formPoly
import Theorems.hex_bf.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_AI_symm_expand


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
theorem _root_.solution {σ : Type} [Fintype σ] (n : ℕ) (a : (Fin n → σ) → ℝ)
    (ha : ∀ (π : Equiv.Perm (Fin n)) w, a (w ∘ π) = a w) (c e : σ → ℝ) (t : ℝ) :
    MvPolynomial.eval (fun x => c x + t * e x) (formPoly n a) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * polar n a (mix j e c) := by
  have h := symm_expand (pml n a) (pml_symm n a ha) e c t
  simp only [pml_apply] at h
  have hc : (fun x => c x + t * e x) = c + t • e := by
    funext x
    simp
  rw [hc, eval_formPoly]
  exact h
end PositivityTheory.Xgp.thma_alg
