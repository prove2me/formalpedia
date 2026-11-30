-- Prove2me | solution 1 for overlap_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:35:48.592223+00:00
-- url     : https://prove2.me/submissions/17faae11-d16c-4006-a282-4d65941b10b2

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Theorems.hex_cb.hex_34.Thm_overlap_component_outer_Iio


set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution [T2Space M]
    (U V : OpenPartialHomeomorph M NNReal) {v : NNReal}
    (hUt : U.target = Iio v)
    (hV : IsConnected V.source)
    (hUV : (U.source \ V.source).Nonempty)
    (hVU : (V.source \ U.source).Nonempty)
    (hne : (U.source ∩ V.source).Nonempty) :
    IsConnected (U.source ∩ V.source) := by
  set S := U.source ∩ V.source with hSdef
  obtain ⟨x, hx⟩ := hne
  have hSU : S ⊆ U.source := inter_subset_left
  have hkey : S = connectedComponentIn S x := by
    apply subset_antisymm _ (connectedComponentIn_subset S x)
    intro y hy
    obtain ⟨qx, hqx, hix⟩ := overlap_component_outer_Iio U V hUt hV hUV hVU hx
    obtain ⟨qy, hqy, hiy⟩ := overlap_component_outer_Iio U V hUt hV hUV hVU hy
    obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt hqx hqy)
    have hzx : z ∈ U '' connectedComponentIn S x :=
      hix ▸ mem_Ioo.mpr ⟨lt_of_le_of_lt (le_max_left _ _) hz1, hz2⟩
    have hzy : z ∈ U '' connectedComponentIn S y :=
      hiy ▸ mem_Ioo.mpr ⟨lt_of_le_of_lt (le_max_right _ _) hz1, hz2⟩
    obtain ⟨w1, hw1, hw1z⟩ := hzx
    obtain ⟨w2, hw2, hw2z⟩ := hzy
    have hw12 : w1 = w2 :=
      U.injOn (hSU (connectedComponentIn_subset _ _ hw1))
        (hSU (connectedComponentIn_subset _ _ hw2)) (hw1z.trans hw2z.symm)
    have h1 : connectedComponentIn S x = connectedComponentIn S w1 :=
      connectedComponentIn_eq hw1
    have h2 : connectedComponentIn S y = connectedComponentIn S w2 :=
      connectedComponentIn_eq hw2
    rw [h1, hw12, ← h2]
    exact mem_connectedComponentIn hy
  rw [hkey]
  exact isConnected_connectedComponentIn_iff.mpr hx
