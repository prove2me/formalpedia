-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KeyAsm.rreg_toMK_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:17:42.85034+00:00
-- url     : https://prove2.me/submissions/90d84563-54b3-4fc6-91fc-5e748ed9cee9

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
import Theorems.hex_d0.hex_bd.Thm_GlobalTheory_CompanionTheory_KeyAsm_toMK_mem
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn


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
theorem _root_.solution (k k' : KG ε) :
    rreg ε (toMK (k * k')) = (rreg ε (toMK k)).comp (rreg ε (toMK k')) :=
  (rreg_isURepOn ε).1.2 _ (toMK_mem k) _ (toMK_mem k')
end GlobalTheory.CompanionTheory.KeyAsm
