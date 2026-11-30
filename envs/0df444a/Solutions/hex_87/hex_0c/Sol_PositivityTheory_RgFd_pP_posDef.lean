-- Prove2me | solution 1 for PositivityTheory.RgFd.pP_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:02:12.344228+00:00
-- url     : https://prove2.me/submissions/57630066-d62d-4bbb-85f1-56cef2fc4f0d

import Definitions.hex_8c.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_PhiMul
import Definitions.hex_39.hex_56.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LocalA
import Definitions.hex_7c.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ContinuousOnFderivPhiP
import Definitions.hex_a9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_PositiveDefiniteConjugates_PhiCont
import Theorems.hex_02.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_polar_L_inP
import Theorems.hex_17.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exp_noncompactPart_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace PositivityTheory.RgFd
theorem _root_.solution {ε : Fin n → Bool} (g : UJ ε) : (pP (toM g)).PosDef :=
  exp_noncompactPart_posDef (PolarDecomposition.polar_L_inP (ε := ε) g.2)
end PositivityTheory.RgFd
