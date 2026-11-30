-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.LvBd.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:57.013457+00:00
-- url     : https://prove2.me/submissions/5c6f3e21-7c28-4a24-a338-23f8cac717ab

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_cb.hex_83.Thm_GlobalTheory_Mean4O_InterpFam_lv_pos_nonneg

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
namespace LvBd
theorem _root_.solution {Om P : LocPot X} {K K' : ℝ} (h : LvBd A Om K P) (hpos : IsPosPot A Om) (hK : K ≤ K') :
    LvBd A Om K' P := fun j y hy w =>
  (h j y hy w).trans (mul_le_mul_of_nonneg_right hK (lv_pos_nonneg hpos hy w))
end LvBd
end GlobalTheory.Mean4O.InterpFam
