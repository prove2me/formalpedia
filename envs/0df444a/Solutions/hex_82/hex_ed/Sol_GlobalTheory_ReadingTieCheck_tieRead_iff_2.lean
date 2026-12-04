-- Prove2me | solution 2 for GlobalTheory.ReadingTieCheck.tieRead_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:30:31.258551+00:00
-- url     : https://prove2.me/submissions/768d34fb-aca2-40c9-b92f-337c7e3911fe

import Mathlib
import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsExpoScalar
import Definitions.hex_23.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsTie
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_c4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PoincarePointwiseStatement
import Definitions.hex_1a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RecordAllSgZeroIff
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_CoefFnEqZeroOfNotPos
import Theorems.hex_8a.hex_7b.Thm_GlobalTheory_ReadingTieCheck_reading_mem_SS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReadingTieCheck
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj.FJ Formalism.L2.Pj.QAt MeasureTheory GlobalTheory.TorusFourier GlobalTheory.MaxCuspKilled
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ)
namespace GlobalTheory.ReadingTieCheck
theorem _root_.solution : TieReadSt h j ↔ ∀ u : WeightFamilies.Wt D j, JInjRd T j (wtA u) u.n :=
  ⟨fun H => H.2, fun H => ⟨reading_mem_SS h j, H⟩⟩
end GlobalTheory.ReadingTieCheck
