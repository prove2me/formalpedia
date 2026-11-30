-- Prove2me | solution 1 for PositivityTheory.RgHe3.CasimirBoundOperators.comm_bOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:09:43.724794+00:00
-- url     : https://prove2.me/submissions/7e8defcd-ae2b-4b91-b940-123969b3f22b

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
import Theorems.hex_32.hex_35.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_bOp_apply
import Theorems.hex_fe.hex_31.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_comm_uOp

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
variable {Ω : Module.End ℂ M}
namespace PositivityTheory.RgHe3.CasimirBoundOperators
theorem _root_.solution {f : Module.End ℂ M} (hf : ∀ x, f (Ω x) = Ω (f x)) (κ R : ℝ) (x : M) :
    f (bOp Ω κ R x) = bOp Ω κ R (f x) := by
  rw [bOp_apply, bOp_apply, map_add, map_smul, comm_uOp hf, comm_uOp hf]
end PositivityTheory.RgHe3.CasimirBoundOperators
