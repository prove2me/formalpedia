-- Prove2me | solution 1 for isOpen_connectedComponentIn_chart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:28:23.853987+00:00
-- url     : https://prove2.me/submissions/bcd59202-2271-4426-aa62-58ebe10baf3e

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Theorems.hex_cb.hex_d8.Thm_OpenPartialHomeomorph_image_connectedComponentIn

set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace Y]
    (φ : OpenPartialHomeomorph X Y) {S : Set X} (hS : S ⊆ φ.source)
    (hSo : IsOpen S) (x : X) :
    IsOpen (connectedComponentIn S x) := by
  by_cases hx : x ∈ S
  · have key := OpenPartialHomeomorph.image_connectedComponentIn φ hS hx
    have hWS : connectedComponentIn S x ⊆ S := connectedComponentIn_subset S x
    have hopen : IsOpen (connectedComponentIn (φ '' S) (φ x)) :=
      (φ.isOpen_image_of_subset_source hSo hS).connectedComponentIn
    have hsub : connectedComponentIn (φ '' S) (φ x) ⊆ φ.target := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hy
      exact φ.map_source (hS hz)
    have hrw : connectedComponentIn S x
        = φ.symm '' connectedComponentIn (φ '' S) (φ x) := by
      rw [← key]
      exact (φ.toPartialEquiv.symm_image_image_of_subset_source (hWS.trans hS)).symm
    rw [hrw]
    exact φ.isOpen_image_symm_of_subset_target hopen hsub
  · rw [connectedComponentIn_eq_empty hx]
    exact isOpen_empty
