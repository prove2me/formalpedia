-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_matAct_eq_4d9e48f5a2cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:31.54911+00:00
-- url     : https://prove2.me/submissions/f86530de-4881-4274-8bd2-ff31d89ac076

import Mathlib
import Definitions.hex_6a.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockFnField
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Theorems.hex_2c.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_matAct_le_d2aa1308fd50
import Theorems.hex_a5.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isInvMat_mul
import Theorems.hex_0f.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_matAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace TwoBlockFnField
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] (x : Ix κ → Ω)
    (B : Matrix (Ix κ) (Ix κ) ℚ) (hB : IsInvMat B) :
    blockFnField (ι := GlobalTheory κ) (matAct B x) = blockFnField (ι := GlobalTheory κ) x := by
  classical
  obtain ⟨B', -, h⟩ := isInvMat_mul hB
  refine le_antisymm (TwoBlockFnField.matAct_le x B) ?_
  have := TwoBlockFnField.matAct_le (matAct B x) B'
  rwa [matAct_matAct h] at this
end TwoBlockFnField
end GroundTheory.Heights₂.Heights.HilbertSamuel
