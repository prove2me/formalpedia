-- Prove2me | solution 1 for PositivityTheory.RgHe3.CasimirBoundOperators.inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:33:12.497587+00:00
-- url     : https://prove2.me/submissions/85618e12-6d78-4a60-b13c-65798da4d2eb

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
import Theorems.hex_d6.hex_75.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_left_inv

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
variable {n : ℕ} {ε : Fin n → Bool}
namespace PositivityTheory.RgHe3.CasimirBoundOperators
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) : g⁻¹ = Jm ε * gᴴ * Jm ε :=
  Matrix.inv_eq_left_inv (left_inv hg)
end PositivityTheory.RgHe3.CasimirBoundOperators
