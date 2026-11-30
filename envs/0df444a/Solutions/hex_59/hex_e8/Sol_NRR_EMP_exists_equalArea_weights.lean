-- Prove2me | solution 1 for NRR.EMP.exists_equalArea_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:25:33.558279+00:00
-- url     : https://prove2.me/submissions/bb217066-b614-4a09-bc6d-477f0e2d5a40

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_7a.hex_34.Def_NRR_EMP_OptimalTransportCore
import Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
import Theorems.hex_67.hex_97.Thm_NRR_EMP_powerDiagram_equalArea_weights_exists_core


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    ∃ w : Fin n → ℝ, EMP.IsEqualAreaWeight K s w :=
  EMP.powerDiagram_equalArea_weights_exists_core K s hn hs
end EMP
end NRR
