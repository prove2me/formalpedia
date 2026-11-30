-- Prove2me | solution 1 for GlobalTheory.LeviOnly.locDens_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:46:35.992214+00:00
-- url     : https://prove2.me/submissions/ef78a907-4035-42f1-92cd-ea3ad0964e73

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Theorems.hex_3d.hex_3d.Thm_GlobalTheory_LeviOnly_hessC_eq_of_levi
import Theorems.hex_a6.hex_cf.Thm_GlobalTheory_LeviOnly_pot_two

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
open GlobalTheory GlobalTheory.LeviOnly
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.LeviOnly
theorem _root_.solution {P Q : Fin e → LocPot X} (hP : ∀ i, IsPotential A (P i)) (hQ : ∀ i, IsPotential A (Q i))
    (h : ∀ i, LeviEq A (P i) (Q i)) (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) :
    locDens A P j y = locDens A Q j y := by
  have hH : (fun k => hessC (fun y' => (P k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y) =
      fun k => hessC (fun y' => (Q k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y := by
    funext k
    exact hessC_eq_of_levi (pot_two (hP k) _ j hy ((P k).mem_U _)) (pot_two (hQ k) _ j hy ((Q k).mem_U _))
      (h k j y hy)
  unfold locDens maDens
  rw [hH]
end GlobalTheory.LeviOnly
