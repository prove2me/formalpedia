-- Prove2me | solution 1 for Formalism.MainNotions.DIV.theta_field_admissible_of_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:18.383165+00:00
-- url     : https://prove2.me/submissions/512ec6fc-2806-4990-8707-c36682baf47a

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_70.hex_a3.Thm_Formalism_MainNotions_DIV_theta_valuation_bound_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {D : D7} (L : SizeData₂ D) {V : DivX D} {Lc : placeRankTwoOne.Loc D V} (X : sizeConstantAtParamsWeight.Loc D V Lc)
namespace Formalism.MainNotions.DIV
theorem _root_.solution {P : ModuliIntegralCharts.Prov D} (T : TieJet X P) (CP AP Crr : ℝ) (hR : 2 ≤ Crr) (hC : 16 ≤ CP)
    (hA : 7 ≤ AP) (h : ModuliIntegralCharts.LinkConditions D P) (hr : FieldSizeClauses L X CP AP Crr) :
    sizeConstantAtParamsWeight.adm5 D L V Lc X CP AP Crr :=
  ⟨fun s hl hq => ⟨(hr.1 s hl hq).1, fun hN _ => theta_valuation_bound_of L X T CP AP Crr hR hC hA h s hl hN.2.1.symm,
    (hr.1 s hl hq).2⟩, hr.2⟩
end Formalism.MainNotions.DIV
