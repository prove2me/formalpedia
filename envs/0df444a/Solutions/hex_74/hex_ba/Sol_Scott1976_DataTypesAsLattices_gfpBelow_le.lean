-- Prove2me | solution 1 for Scott1976.DataTypesAsLattices.gfpBelow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:05:19.978146+00:00
-- url     : https://prove2.me/submissions/98ae0253-1bf2-422b-a418-c4d5628b3c68

import Definitions.hex_1e.hex_a3.Def_Scott1976_DataTypesAsLattices_Lambda
import Definitions.hex_c1.hex_c3.Def_Scott1976_DataTypesAsLattices_Retracts
import Theorems.hex_1b.hex_8b.Thm_Scott1976_DataTypesAsLattices_isScottContinuous_monotone
import Theorems.hex_fd.hex_4d.Thm_Scott1976_DataTypesAsLattices_mem_botElem
import Theorems.hex_a8.hex_30.Thm_Scott1976_DataTypesAsLattices_mem_e
import Theorems.hex_6d.hex_63.Thm_Scott1976_DataTypesAsLattices_mem_ofNat
import Theorems.hex_7d.hex_d6.Thm_Scott1976_DataTypesAsLattices_mem_scottUnion
import Theorems.hex_4b.hex_8d.Thm_Scott1976_DataTypesAsLattices_mem_topElem
attribute [local simp] Scott1976.DataTypesAsLattices.mem_botElem
attribute [local simp] Scott1976.DataTypesAsLattices.mem_e
attribute [local simp] Scott1976.DataTypesAsLattices.mem_ofNat
attribute [local simp] Scott1976.DataTypesAsLattices.mem_topElem



set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
namespace Scott1976.DataTypesAsLattices
theorem _root_.solution {f : Pomega → Pomega} (hf : IsScottContinuous f) (b : Pomega)
    (_hb : f b ⊆ b) : gfpBelow f b ⊆ b := by
  have hg : IsScottContinuous (fun z => f z ∩ b) := by
    intro x
    ext k
    constructor
    · intro ⟨hkf, hkb⟩
      have : k ∈ scottUnion f x := by rwa [← hf x]
      obtain ⟨n, hn, hkn⟩ := mem_scottUnion.mp this
      exact mem_scottUnion.mpr ⟨n, hn, hkn, hkb⟩
    · intro hk
      obtain ⟨n, hn, hkn, hkb⟩ := mem_scottUnion.mp hk
      exact ⟨isScottContinuous_monotone hf hn hkn, hkb⟩
  have hpre : (fun z => f z ∩ b) b ⊆ b := Set.inter_subset_right
  -- iterates stay below `b`
  have hiter : ∀ n, iterateBot (fun z => f z ∩ b) n ⊆ b := by
    intro n
    induction n with
    | zero => simp [iterateBot, botElem]
    | succ n ih =>
      intro k hk
      simp [iterateBot] at hk
      exact hk.2
  intro k hk
  obtain ⟨n, hkn⟩ := Set.mem_iUnion.mp hk
  exact hiter n hkn
end Scott1976.DataTypesAsLattices
