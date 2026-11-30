-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.ColStd.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:08:42.017161+00:00
-- url     : https://prove2.me/submissions/33068638-edb4-4ec7-80a5-8022d7ac4a15

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
namespace ColStd
theorem _root_.solution {X Y : Mat k r} (hX : ColStd X) (hY : ColStd Y) : ColStd (X * Y) := fun j hj => by
  rw [← Matrix.mulVec_mulVec, hY j hj, hX j hj]
end ColStd
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
