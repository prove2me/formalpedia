-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KeyAsm.rreg_toMK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:10.861879+00:00
-- url     : https://prove2.me/submissions/0d38be59-8032-45bb-b713-7b483ed48ec4

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
import Theorems.hex_b4.hex_fd.Thm_GlobalTheory_CompanionTheory_KeyAsm_rreg_toMK_mul
import Theorems.hex_84.hex_f0.Thm_GlobalTheory_CompanionTheory_KeyAsm_rreg_toMK_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace GlobalTheory.CompanionTheory.KeyAsm
theorem _root_.solution (k : KG ε) (v : L2 ε) : rreg ε (toMK k) (rreg ε (toMK k⁻¹) v) = v := by
  have h := rreg_toMK_mul k k⁻¹
  rw [mul_inv_cancel, rreg_toMK_one] at h
  exact (DFunLike.congr_fun h v).symm
end GlobalTheory.CompanionTheory.KeyAsm
