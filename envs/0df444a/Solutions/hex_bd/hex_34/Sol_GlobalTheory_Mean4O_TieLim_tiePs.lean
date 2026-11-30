-- Prove2me | solution 1 for GlobalTheory.Mean4O.TieLim.tiePs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:11:16.711646+00:00
-- url     : https://prove2.me/submissions/10c4d935-6960-478b-b60b-32153e539604

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] Man.top Man.cpt Man.t2 Man.ne
attribute [instance] Calc.grp Calc.mod
variable {D : D7} (Y : ShimX D.what₂.Tau)
variable {Y} (T : Real0 Y) (A : SlopeTestRemainingChoices Y)
variable {T A}
namespace GlobalTheory.Mean4O
namespace TieLim
theorem _root_.solution (h : TieLim T A) (hc : T.Conv) : TiePs T A := fun B hB c =>
  ⟨(h B hB c).1.totalDegree_le, fun u s => by
    obtain ⟨a, ha⟩ := hc B hB c u s
    rwa [(h B hB c).2 u s a ha]⟩
end TieLim
end GlobalTheory.Mean4O
