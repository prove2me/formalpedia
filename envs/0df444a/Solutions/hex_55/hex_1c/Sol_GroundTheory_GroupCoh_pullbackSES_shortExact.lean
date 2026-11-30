-- Prove2me | solution 1 for GroundTheory.GroupCoh.pullbackSES_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T03:49:25.940055+00:00
-- url     : https://prove2.me/submissions/583b464b-38c4-43fe-a266-21d65c78795e

import Mathlib
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
import Definitions.hex_3c.hex_d7.Def_GroundTheory_TateCohomology_PullbackExtension
import Theorems.hex_69.hex_d9.Thm_GroundTheory_GroupCoh_function_exact_of_shortExact
import Theorems.hex_4e.hex_f7.Thm_GroundTheory_GroupCoh_shortExact_of_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (S : ShortComplex (Rep.{u} k G)) {Y : Rep.{u} k G} (β : Y ⟶ S.X₃)
variable {S}
namespace GroundTheory.GroupCoh
theorem _root_.solution (hS : S.ShortExact) : (pullbackSES S β).ShortExact := by
  have hex := function_exact_of_shortExact hS
  have hinj : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have hsurj : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  refine shortExact_of_linear ?_ ?_ ?_
  · intro a b hab
    exact hinj (congrArg (fun p : pullbackRep S β => p.1.1) hab)
  · intro y
    obtain ⟨x, hx⟩ := hsurj (β.hom y)
    exact ⟨⟨(x, y), mem_pullbackSubmodule.2 hx⟩, rfl⟩
  · intro p hp
    have hp2 : p.1.2 = 0 := hp
    have hg : S.g.hom p.1.1 = 0 := by
      rw [(mem_pullbackSubmodule.1 p.2), hp2, map_zero]
    obtain ⟨x, hx⟩ := (hex p.1.1).1 hg
    refine ⟨x, Subtype.ext (Prod.ext hx hp2.symm)⟩
end GroundTheory.GroupCoh
