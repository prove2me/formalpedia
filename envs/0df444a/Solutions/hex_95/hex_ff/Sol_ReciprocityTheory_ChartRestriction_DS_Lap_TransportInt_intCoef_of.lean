-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt.intCoef_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:49:20.426167+00:00
-- url     : https://prove2.me/submissions/92853ca8-9b9e-4503-b6af-3e525e3d8ce3

import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Theorems.hex_2e.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_integrable_coef_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
theorem _root_.solution (hIS : S0.IntSStatement) (hDD : DecDerivStatement) : Transport.IntCoefStatement := by
  intro k r hk ε lam h hgap u Vp _ _ _ T μ hμ P hP z c π μW μN hB v₁ v₂ ξ x₀ x hx₀ hx
  exact integrable_coef_of hIS hDD hk hgap T hμ hP hB v₁ v₂ ξ hx₀ hx
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
