-- Prove2me | solution 1 for GlobalTheory.RowBd.one_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:20:40.089485+00:00
-- url     : https://prove2.me/submissions/df0c3d8e-1d28-483e-9d53-5b3061506749

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FirstDiffStatement
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeRowDifferenceSummableBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.RowBd
namespace GlobalTheory.RowBd
theorem _root_.solution {x : ℤ × ℤ} (hx : x ≠ 0) : 1 ≤ ‖x‖ := by
  rw [Prod.norm_def, Int.norm_eq_abs, Int.norm_eq_abs]
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h => hx (Prod.ext h1 h)
    exact le_max_of_le_right (by exact_mod_cast Int.one_le_abs h2)
  · exact le_max_of_le_left (by exact_mod_cast Int.one_le_abs h1)
end GlobalTheory.RowBd
