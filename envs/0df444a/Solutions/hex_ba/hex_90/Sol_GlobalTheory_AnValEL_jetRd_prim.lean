-- Prove2me | solution 1 for GlobalTheory.AnValEL.jetRd_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:39:24.00932+00:00
-- url     : https://prove2.me/submissions/835c10c5-2e20-4113-997e-f000415197ef

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetRdMulInvPow
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CorrOfJetsOfAnalyticFrameProducts
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppLESpMapJetPt
import Definitions.hex_9e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJets
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Definitions.hex_73.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNormalisedIsoReadingOneAnalyticFrame
import Definitions.hex_b7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticLineBundleFrameEqAppellHumbert
import Theorems.hex_c5.hex_05.Thm_GlobalTheory_AnValEL_graphL_apply
import Theorems.hex_f9.hex_db.Thm_GlobalTheory_AnValJetGlob_jetRd_pullGen
import Theorems.hex_c8.hex_b4.Thm_GlobalTheory_AnVal_PrimRd_prim_reading
import Theorems.hex_03.hex_64.Thm_GlobalTheory_AnVal_jetPts_jetMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnValEL
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
open ReciprocityTheory.ChartRestriction.G.TB.ValAt
open scoped ContDiff
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ] [StarRing (𝓞 E)] {y : FrPt Xo c ℂ} {g : ℕ}
  {ty : Fin g → (E →+* ℂ)} {el : Fin g ≃ Lt1 Dw} (Φ : AnPt y g ty el)
namespace GlobalTheory.AnValEL
theorem _root_.solution (wP : PrimTy H Xo) (hP : IsPrim wP) (m : ℕ) :
    Φ.toAnFr.JetRd (n := 1) m _ _ (LB.pullGen Xo.univ.t.PP.L _ _ wP (Φ.jx m).left)
      (Sum.elim (fun _ => LinearMap.proj 0) fun I => psumL 2 g I ∘ₗ graphL ty H.w0) := by
  obtain ⟨hq, hx⟩ := (GlobalTheory.AnVal.jetPts_jetMap E H Dw l Xo c y g ty el Φ 1 m).2.2.2.2
  rw [hx]
  refine GlobalTheory.AnValJetGlob.jetRd_pullGen _ _ _ _ _ Φ.toAnFr 1 m _ _ _ _ wP _ _ hq fun v => ?_
  have := (GlobalTheory.AnVal.PrimRd.prim_reading E H Dw l Xo c y g ty el Φ).2 wP hP (colsOf 1 g v 0)
  convert this using 1
  · rfl
  funext k
  rcases k with k | I
  · rfl
  · show psumL 2 g I (graphL ty H.w0 _) = _
    rw [graphL_apply]
    rfl
end GlobalTheory.AnValEL
