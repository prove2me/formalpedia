-- Prove2me | solution 1 for NRR.EMP.normalizedWeight_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:29:00.334813+00:00
-- url     : https://prove2.me/submissions/74fa588c-9dea-4d16-b4db-1150dc760634

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Theorems.hex_75.hex_af.Thm_NRR_EMP_exists_normalized_equalArea_weight


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    EMP.WeightNormalized (EMP.normalizedWeight K s hn hs) :=
  (Classical.choice (EMP.exists_normalized_equalArea_weight K s hn hs)).2.2
end EMP
end NRR
