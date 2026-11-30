-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.smc_cpart_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:17:20.41413+00:00
-- url     : https://prove2.me/submissions/c205571a-aee8-42b6-b4b1-5c96370410d1

import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_3a.hex_13.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LieOperatorConjHolds
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Theorems.hex_ca.hex_2d.Thm_Formalism_REAL_complex_parts_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : inG ε P) (hQ : inG ε Q) :
    S7.cpart1 ε (P + Complex.I • Q) = P ∧ S7.cpart2 ε (P + Complex.I • Q) = Q :=
  Formalism.REAL.complex_parts_unique hP hQ
end ReciprocityTheory.ChartRestriction.DS
