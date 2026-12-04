-- Prove2me | solution 1 for PI.AprimeInfW.kappa_c1_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:55:48.533267+00:00
-- url     : https://prove2.me/submissions/b05e6d01-2aba-4ef8-97ad-e2b3028cfa6e

import Mathlib
import Definitions.hex_ca.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_TupStdOfTwo
import Definitions.hex_31.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_RmulFactsHolds
import Definitions.hex_2e.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperOne
import Definitions.hex_81.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacCut
import Definitions.hex_8d.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarMapContDiffAtBase
import Theorems.hex_65.hex_ba.Thm_PI_AprimeInfW_kap0_zero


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
theorem _root_.solution (h : KapSm) : LieComplementChartContDiffAt := by
  intro D X u' ψ hT μinf νinf fibInf hP hb c S ι _ L hc hL
  exact ⟨h X u' ψ hT μinf νinf fibInf hP hb c S L hc hL, by rw [kap0_zero, one_smul]⟩
end PI.AprimeInfW
