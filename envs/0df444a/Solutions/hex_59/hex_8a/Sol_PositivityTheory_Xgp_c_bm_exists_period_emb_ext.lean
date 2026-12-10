-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_period.emb_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:48:42.511148+00:00
-- url     : https://prove2.me/submissions/168050b1-afc6-4b01-805a-1de14cefd142

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_4c.hex_b4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsDerivAt0Congr
import Definitions.hex_79.hex_b3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_DerivZero
import Definitions.hex_9c.hex_20.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsSumframe
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_e4.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPointStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_14.hex_5b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_FamilyPeriod
import Theorems.hex_ee.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_ringHom_ext
import Theorems.hex_fe.hex_57.Thm_GlobalTheory_ConjPermutes_ringHom_ext
import Theorems.hex_5c.hex_1c.Thm_GlobalTheory_LevelGroup_ringHom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace PositivityTheory.Xgp.c_bm_exists_period
theorem _root_.solution {σ σ' : E →+* ℂ} (h : ∀ t : 𝓞 E, σ t = σ' t) : σ = σ' :=
  IsFractionRing.ringHom_ext (A := 𝓞 E) h
end PositivityTheory.Xgp.c_bm_exists_period
