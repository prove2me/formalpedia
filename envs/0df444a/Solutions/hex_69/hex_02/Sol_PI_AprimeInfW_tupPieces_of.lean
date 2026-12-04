-- Prove2me | solution 1 for PI.AprimeInfW.tupPieces_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:02:23.864414+00:00
-- url     : https://prove2.me/submissions/7760df2b-40f1-4e75-8bf1-70eee66c6c4a

import Mathlib
import Definitions.hex_2b.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HermEuc
import Definitions.hex_43.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SquareChartC1Local
import Definitions.hex_ca.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_TupStdOfTwo
import Theorems.hex_8f.hex_32.Thm_PI_AprimeInfW_hermEuc
import Theorems.hex_22.hex_ab.Thm_PI_AprimeInfW_square_chart_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (h1 : PolarMapContDiffAtBase) (h2 : TupDet) : TupPieces := by
  intro D X u' ψ hT μinf νinf fibInf hP
  obtain ⟨Ω, a, hC, hD⟩ := square_chart_c1 X u' ψ hT μinf νinf fibInf hP
  obtain ⟨η, hη, eH, cν, hadd, hν⟩ := hermEuc X u' ψ hT μinf νinf fibInf hP
  refine ⟨Ω, a, hC, η, hη, eH, cν, hν, fun hb c S ι _ L hc hL => ⟨?_, ?_⟩⟩
  · exact h1 X u' ψ hT μinf νinf fibInf hP Ω a hC hD eH hadd hb c S L hc hL
  · exact h2 X u' ψ hT μinf νinf fibInf hP Ω a hC hD eH cν hadd hν hb c S L hc hL
end PI.AprimeInfW
