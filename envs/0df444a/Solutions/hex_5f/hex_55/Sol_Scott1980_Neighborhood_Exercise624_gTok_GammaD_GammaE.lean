-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.gTok_GammaD_GammaE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:30.248521+00:00
-- url     : https://prove2.me/submissions/ec2421c7-6e84-4d7f-8c62-7ffec9a9fbc4

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
import Theorems.hex_4c.hex_d9.Thm_Scott1980_Neighborhood_Exercise624_nil_mem_gTok
import Theorems.hex_1b.hex_c5.Thm_Scott1980_Neighborhood_Exercise624_gTok_mono
import Theorems.hex_bf.hex_57.Thm_Scott1980_Neighborhood_Exercise624_mem_gTok_iUnion
import Theorems.hex_2a.hex_54.Thm_Scott1980_Neighborhood_Exercise624_pIter_fst_subset_GammaD
import Theorems.hex_21.hex_1e.Thm_Scott1980_Neighborhood_Exercise624_pIter_snd_subset_GammaE
import Theorems.hex_ce.hex_24.Thm_Scott1980_Neighborhood_Subsystem_antisymm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution : gTok GammaD GammaE = GammaE := by
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨n, hn⟩ :=
      mem_gTok_iUnion (a := fun n => (pIter n).1) (b := fun n => (pIter n).2) hw
    exact Set.mem_iUnion.mpr ⟨n + 1, hn⟩
  · intro w hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
    cases n with
    | zero =>
        have hw0 : w = [] := hn; subst hw0; exact nil_mem_gTok _ _
    | succ m =>
        exact gTok_mono (pIter_fst_subset_GammaD m) (pIter_snd_subset_GammaE m) hn
end Scott1980.Neighborhood.Exercise624
