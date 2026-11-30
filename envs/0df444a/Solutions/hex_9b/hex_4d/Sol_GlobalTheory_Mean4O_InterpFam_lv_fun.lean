-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.lv_fun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:04.773791+00:00
-- url     : https://prove2.me/submissions/c3f8243c-11ed-4ec7-8a92-0fb06bf219eb

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.Mean4O.InterpFam
theorem _root_.solution {u p : X → ℝ} {j : Fin A.n} {y : Fin e → ℂ} (hu : TwiceDifferentiableInChart A (LocPot.ofFun u) j y)
    (hp : TwiceDifferentiableInChart A (LocPot.ofFun p) j y) (c : ℝ) (w : Fin e → ℂ) :
    leviAt A (LocPot.ofFun fun x => u x + c * p x) j y w =
      leviAt A (LocPot.ofFun u) j y w + c * leviAt A (LocPot.ofFun p) j y w :=
  levi_add_smul c hu hp w
end GlobalTheory.Mean4O.InterpFam
