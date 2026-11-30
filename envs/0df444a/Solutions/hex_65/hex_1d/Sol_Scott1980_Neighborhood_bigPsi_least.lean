-- Prove2me | solution 1 for Scott1980.Neighborhood.bigPsi_least
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:55:10.956589+00:00
-- url     : https://prove2.me/submissions/f2462917-96d1-4140-937c-4e0622c3bfd0

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
import Theorems.hex_d1.hex_09.Thm_Scott1980_Neighborhood_bigPsi_apply
import Theorems.hex_02.hex_4c.Thm_Scott1980_Neighborhood_toApproxMap_toFilter_fixMap
import Theorems.hex_b4.hex_b0.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_le_of_toElementMap_le
import Theorems.hex_f9.hex_49.Thm_Scott1980_Neighborhood_fixMap_toElementMap


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution (V : NeighborhoodSystem α) (θ : (funSpace (funSpace V V) V).Element)
    (hθ : (bigPsi V).toElementMap θ ≤ θ) : toFilter (fixMap V) ≤ θ := by
  -- transport `Ψ(θ) ⊑ θ` to the pointwise pre-fixed-point inequality on maps.
  have hθ' : toApproxMap ((bigPsi V).toElementMap θ) ≤ toApproxMap θ := by
    rw [← funSpaceEquiv_apply, ← funSpaceEquiv_apply]
    exact (funSpaceEquiv (funSpace V V) V).monotone hθ
  have hpre : ∀ f, (toApproxMap f).toElementMap ((toApproxMap θ).toElementMap f)
      ≤ (toApproxMap θ).toElementMap f := by
    intro f
    have h := (le_iff_toElementMap_le.mp hθ') f
    rwa [bigPsi_apply] at h
  -- conclude `fix ⊑ θ` pointwise via Theorem 4.1's minimality.
  apply (funSpaceEquiv (funSpace V V) V).le_iff_le.mp
  rw [funSpaceEquiv_apply, funSpaceEquiv_apply, toApproxMap_toFilter_fixMap, le_iff_toElementMap_le]
  intro f
  rw [fixMap_toElementMap]
  exact fixElement_le_of_toElementMap_le (toApproxMap f) (hpre f)
end Scott1980.Neighborhood
