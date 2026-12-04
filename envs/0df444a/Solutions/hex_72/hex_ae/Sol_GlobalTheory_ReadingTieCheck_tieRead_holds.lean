-- Prove2me | solution 1 for GlobalTheory.ReadingTieCheck.tieRead_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:09:30.855481+00:00
-- url     : https://prove2.me/submissions/6d01f058-2274-4470-8f05-475b15de5798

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
import Theorems.hex_82.hex_ed.Thm_GlobalTheory_ReadingTieCheck_tieRead_iff
import Theorems.hex_a0.hex_8b.Thm_GlobalTheory_ReadingIndependence_jInjRd_of_laws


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
theorem _root_.solution (hj : InR D j) : TieReadSt h j :=
  (tieRead_iff h j).2 fun u =>
    GlobalTheory.ReadingIndependence.jInjRd_of_laws T h.toLawsCore.toLawsM hj (wtA u) u.n
end GlobalTheory.ReadingTieCheck
