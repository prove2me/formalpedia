-- Prove2me | solution 1 for GlobalTheory.Mean4O.Real0.Pts.mean_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:41:03.020136+00:00
-- url     : https://prove2.me/submissions/fb98bcfd-9a7b-40b0-bbb4-b84ee75c9c37

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
variable (H : Ht Y)
variable {T} (P : T.Pts)
namespace GlobalTheory.Mean4O
namespace Real0.Pts
theorem _root_.solution {c : Y.Comp} {y : Y.Pt} {g g' : (T.M c).Fun}
    (h : ∀ σ i, g σ (P.conj c y σ i) ≤ g' σ (P.conj c y σ i)) : P.mean c y g ≤ P.mean c y g' :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h σ i) (by positivity)) (T.M c).κ_pos.le
end Real0.Pts
end GlobalTheory.Mean4O
