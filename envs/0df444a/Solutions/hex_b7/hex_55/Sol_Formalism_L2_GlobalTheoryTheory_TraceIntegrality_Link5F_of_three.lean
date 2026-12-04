-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Link5F_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:37:55.771469+00:00
-- url     : https://prove2.me/submissions/f5e27546-0b79-459a-a51d-067536d387c7

import Mathlib
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_a7.hex_d1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlopeEq
import Theorems.hex_7c.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colSlopeEq_of
import Theorems.hex_94.hex_0c.Thm_Formalism_MainNotions_flipTwoThree_familySlopeLower_of_open
import Theorems.hex_b8.hex_72.Thm_Formalism_MainNotions_flipTwoThree_lower_slope_of_column_slope


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (h1 : TSpanEqVV) (h2 : ZBasisStd) (h3 : ∀ D, QSlope D) : Link5F := by
  unfold Link5F
  intro eps Fm _ _ _
  exact Formalism.MainNotions.flipTwoThree.familySlopeLower_of_open Fm
    ⟨0, fun x _ _ i => Formalism.MainNotions.flipTwoThree.lower_slope_of_column_slope _ (colSlopeEq_of h1 h2 _ (h3 _))⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
