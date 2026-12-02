-- Prove2me | solution 1 for DeGiorgi.ae_on_set_of_ae_on_finite_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:58.918416+00:00
-- url     : https://prove2.me/submissions/14d09c2d-63a8-48e1-b298-388e81bf4394

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} {t : Finset ι}
    {s : Set α} {U : ι → Set α} {P : α → Prop}
    (hcover : s ⊆ ⋃ i ∈ t, U i)
    (hlocal : ∀ i ∈ t, ∀ᵐ x ∂ μ.restrict (U i), P x) :
    ∀ᵐ x ∂ μ.restrict s, P x := by
  have hunion : ∀ᵐ x ∂ μ.restrict (⋃ i ∈ t, U i), P x := by
    rw [ae_restrict_biUnion_finset_iff]
    exact hlocal
  exact ae_restrict_of_ae_restrict_of_subset hcover hunion
end DeGiorgi
