-- Prove2me | solution 1 for GlobalTheory.Mean4.NearWall.abs_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:40:42.945168+00:00
-- url     : https://prove2.me/submissions/a76205fd-1ced-4c68-b188-2a06e9d56ddf

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.NearWall
namespace GlobalTheory.Mean4.NearWall
theorem _root_.solution {α : Type} [Fintype α] (g : α → ℝ) (hg : ∀ x, |g x| ≤ 2) (x₀ : α) :
    |∏ x, g x| ≤ |g x₀| * 2 ^ Fintype.card α := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ x₀), abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  calc ∏ x ∈ Finset.univ.erase x₀, |g x| ≤ ∏ _x ∈ Finset.univ.erase x₀, (2 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun x _ => hg x)
    _ = 2 ^ (Finset.univ.erase x₀).card := by rw [Finset.prod_const]
    _ ≤ 2 ^ Fintype.card α := by
        apply pow_le_pow_right₀ (by norm_num)
        exact Finset.card_le_univ _
end GlobalTheory.Mean4.NearWall
