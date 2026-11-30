-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.lift_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:25:41.858138+00:00
-- url     : https://prove2.me/submissions/41beb6c4-bbc7-4151-ba29-1788246837c4

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
import Theorems.hex_e7.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_PositiveTriangularSet_ms_triPos
import Theorems.hex_a9.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_PositiveTriangularSet_continuous_rmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
namespace ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
theorem _root_.solution (κ : Measure (TriCo N)) (hκ0 : κ (triPos N)ᶜ = 0)
    (hinv : ∀ t0 ∈ triPos N, Measure.map (fun t : TriCo N => triCoOf (upMat t * upMat t0)) κ = κ) :
    (κ.comap Subtype.val : Measure (TG N)).IsMulLeftInvariant := by
  constructor
  intro g
  ext A hA
  rw [Measure.map_apply (measurable_const_mul g) hA, comap_subtype_coe_apply ms_triPos,
    comap_subtype_coe_apply ms_triPos]
  have key : Subtype.val '' ((fun x : TG N => g * x) ⁻¹' A) =
      (fun t : TriCo N => triCoOf (upMat t * upMat g.1)) ⁻¹' (Subtype.val '' A) ∩ triPos N := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨g * x, hx, rfl⟩, x.2⟩
    · rintro ⟨⟨y, hy, hyt⟩, ht⟩
      refine ⟨⟨t, ht⟩, ?_, rfl⟩
      have : g * ⟨t, ht⟩ = y := Subtype.ext (by rw [hyt]; rfl)
      show g * ⟨t, ht⟩ ∈ A
      rw [this]; exact hy
  rw [key, measure_inter_conull hκ0, ← Measure.map_apply (continuous_rmul g.1).measurable
    (MeasurableSet.subtype_image ms_triPos hA), hinv g.1 g.2]
end ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
