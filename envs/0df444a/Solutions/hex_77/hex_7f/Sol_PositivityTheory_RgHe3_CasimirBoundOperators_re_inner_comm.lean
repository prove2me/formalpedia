-- Prove2me | solution 1 for PositivityTheory.RgHe3.CasimirBoundOperators.re_inner_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:31:49.784408+00:00
-- url     : https://prove2.me/submissions/28c2af31-19b5-4bed-8502-73f1cb900c2b

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs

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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirBoundOperators
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace PositivityTheory.RgHe3.CasimirBoundOperators
theorem _root_.solution (x y : M) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  rw [← inner_conj_symm, Complex.conj_re]
end PositivityTheory.RgHe3.CasimirBoundOperators
