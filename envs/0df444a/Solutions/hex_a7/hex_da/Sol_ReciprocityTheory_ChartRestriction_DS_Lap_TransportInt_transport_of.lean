-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt.transport_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:54:12.155615+00:00
-- url     : https://prove2.me/submissions/d179dfa9-5841-4514-9938-d7dfd1d32ea5

import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Theorems.hex_95.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_intCoef_of
import Theorems.hex_75.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_transport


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
theorem _root_.solution (hIS : S0.IntSStatement) (hDD : DecDerivStatement) {k r : ℕ} (hk : 1 ≤ k)
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {u : Fin k → ℝ} {h : ℝ}
    (hgap : GapLap ε lam h) : BesselNZ ε lam u → BesselAll ε lam u :=
  Transport.transport (intCoef_of hIS hDD) hk hgap
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
