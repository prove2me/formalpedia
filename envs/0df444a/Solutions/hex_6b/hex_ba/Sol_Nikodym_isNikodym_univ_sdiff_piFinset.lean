-- Prove2me | solution 1 for Nikodym.isNikodym_univ_sdiff_piFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:32:53.951061+00:00
-- url     : https://prove2.me/submissions/6c97f76f-6af2-44c3-b16d-32df68cb5d10

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion

set_option autoImplicit true
open Nikodym
open scoped Classical
namespace Nikodym
theorem _root_.solution {F : Type*} [Field F] [Fintype F] {h : ℕ} (hh : 2 ≤ h)
    (P : Fin h → Finset F)
    (hP : ∀ u ∈ Fintype.piFinset P, ∃ v : Fin h → F, v ≠ 0 ∧
      ∀ t : F, t ≠ 0 → u + t • v ∉ Fintype.piFinset P) :
    IsNikodym (Finset.univ \ Fintype.piFinset P) := by
  intro u
  by_cases hu : u ∈ Fintype.piFinset P
  · obtain ⟨v, hv0, hv⟩ := hP u hu
    exact ⟨v, hv0, fun t ht ↦ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv t ht⟩⟩
  · have : ∃ j, u j ∉ P j := by
      simpa [Fintype.mem_piFinset] using hu
    obtain ⟨j, hj⟩ := this
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by
      rw [Fintype.card_fin]
      exact Nat.succ_le_iff.mp hh) j
    refine ⟨Pi.single k 1, Pi.single_ne_zero_iff.2 one_ne_zero, fun t _ht ↦ ?_⟩
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    refine not_forall.2 ⟨j, ?_⟩
    convert hj
    simp [Pi.single_eq_of_ne' hk]
end Nikodym
