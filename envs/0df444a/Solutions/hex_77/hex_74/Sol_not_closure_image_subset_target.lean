-- Prove2me | solution 1 for not_closure_image_subset_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:32:37.675259+00:00
-- url     : https://prove2.me/submissions/e6c24677-4400-4dcc-bc00-1ced33e60499

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Theorems.hex_4e.hex_6c.Thm_isOpen_connectedComponentIn_chart
import Theorems.hex_06.hex_27.Thm_mem_connectedComponentIn_of_mem_closure
import Theorems.hex_ea.hex_36.Thm_nonempty_closure_inter_diff


set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution [T2Space M]
    (U V : OpenPartialHomeomorph M NNReal)
    (hUb : Bornology.IsBounded U.target)
    (hV : IsConnected V.source)
    (hVU : (V.source \ U.source).Nonempty)
    {x : M} (hx : x ∈ U.source ∩ V.source) :
    ¬ closure (U '' connectedComponentIn (U.source ∩ V.source) x) ⊆ U.target := by
  intro hcl
  set S := U.source ∩ V.source with hSdef
  set W := connectedComponentIn S x with hWdef
  set A := U '' W with hAdef
  have hSo : IsOpen S := U.open_source.inter V.open_source
  have hSU : S ⊆ U.source := inter_subset_left
  have hWS : W ⊆ S := connectedComponentIn_subset _ _
  -- the closure of the image is compact
  have hAT : A ⊆ U.target := by
    rintro y ⟨w, hw, rfl⟩
    exact U.map_source (hSU (hWS hw))
  have hAcomp : IsCompact (closure A) := (hUb.subset hAT).isCompact_closure
  -- its preimage under `U.symm` is compact, hence closed, and lives in `U.source`
  have hKcomp : IsCompact (U.symm '' closure A) :=
    hAcomp.image_of_continuousOn (U.symm.continuousOn.mono hcl)
  have hKclosed : IsClosed (U.symm '' closure A) := hKcomp.isClosed
  have hKU : U.symm '' closure A ⊆ U.source := by
    rintro z ⟨a, ha, rfl⟩
    exact U.map_target (hcl ha)
  have hWK : W ⊆ U.symm '' closure A := by
    intro w hw
    exact ⟨U w, subset_closure ⟨w, hw, rfl⟩, U.left_inv (hSU (hWS hw))⟩
  have hclWU : closure W ⊆ U.source :=
    (closure_minimal hWK hKclosed).trans hKU
  -- the component's closure must escape into `V.source \ W`
  have hWo : IsOpen W := isOpen_connectedComponentIn_chart U hSU hSo x
  have hWV : (W ∩ V.source).Nonempty := ⟨x, mem_connectedComponentIn hx, hx.2⟩
  obtain ⟨y, hyV, hyU⟩ := hVU
  have hVW : (V.source \ W).Nonempty :=
    ⟨y, hyV, fun hyW => hyU (hSU (hWS hyW))⟩
  obtain ⟨z, hzcl, hzV, hzW⟩ :=
    nonempty_closure_inter_diff hV hWo V.open_source hWV hVW
  have hzS : z ∈ S := ⟨hclWU hzcl, hzV⟩
  exact hzW (mem_connectedComponentIn_of_mem_closure U hSU hSo hzcl hzS)
