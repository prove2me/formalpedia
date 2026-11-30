-- Prove2me | solution 1 for NRR.EMP.exists_equalArea_weights_of_normalizedDeviation_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:42:25.198289+00:00
-- url     : https://prove2.me/submissions/41095976-0254-4ead-b83c-fb5c8ce98db0

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Theorems.hex_f0.hex_4f.Thm_NRR_EMP_normalizedAreaDeviation_eq_zero_iff

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (hzero : ∃ w : EMP.NormalizedWeightSpace n,
      ((EMP.normalizedAreaDeviation K s hn hs w : EMP.NormalizedWeightSpace n) : Fin n → ℝ) = 0) :
    ∃ w : Fin n → ℝ, EMP.IsEqualAreaWeight K s w := by
  obtain ⟨w, hw⟩ := hzero
  exact ⟨w.1, (EMP.normalizedAreaDeviation_eq_zero_iff K s hn hs w).mp hw⟩
end NRR.EMP
