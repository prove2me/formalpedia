-- Prove2me | solution 1 for NRR.EMP.continuous_normalizedAreaDeviation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:41:09.087079+00:00
-- url     : https://prove2.me/submissions/0f972e6b-c7f4-4ccf-9939-4c5a3be0201b

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Theorems.hex_80.hex_61.Thm_NRR_EMP_continuous_areaDeviation_weights


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    Continuous (EMP.normalizedAreaDeviation K s hn hs) := by
  exact Continuous.subtype_mk
    ((EMP.continuous_areaDeviation_weights K s hs).comp continuous_subtype_val) _
end NRR.EMP
