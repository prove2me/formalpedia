-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.fTok_GammaD_GammaE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:38.944594+00:00
-- url     : https://prove2.me/submissions/9dc4c68d-868f-41f4-801f-95a0bb46664d

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
import Theorems.hex_2e.hex_19.Thm_Scott1980_Neighborhood_Exercise624_nil_mem_fTok
import Theorems.hex_23.hex_97.Thm_Scott1980_Neighborhood_Exercise624_fTok_mono
import Theorems.hex_12.hex_de.Thm_Scott1980_Neighborhood_Exercise624_mem_fTok_iUnion
import Theorems.hex_2a.hex_54.Thm_Scott1980_Neighborhood_Exercise624_pIter_fst_subset_GammaD
import Theorems.hex_21.hex_1e.Thm_Scott1980_Neighborhood_Exercise624_pIter_snd_subset_GammaE
import Theorems.hex_ce.hex_24.Thm_Scott1980_Neighborhood_Subsystem_antisymm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution : fTok GammaD GammaE = GammaD := by
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨n, hn⟩ :=
      mem_fTok_iUnion (a := fun n => (pIter n).1) (b := fun n => (pIter n).2) hw
    exact Set.mem_iUnion.mpr ⟨n + 1, hn⟩
  · intro w hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
    cases n with
    | zero =>
        have hw0 : w = [] := hn; subst hw0; exact nil_mem_fTok _ _
    | succ m =>
        exact fTok_mono (pIter_fst_subset_GammaD m) (pIter_snd_subset_GammaE m) hn
end Scott1980.Neighborhood.Exercise624
