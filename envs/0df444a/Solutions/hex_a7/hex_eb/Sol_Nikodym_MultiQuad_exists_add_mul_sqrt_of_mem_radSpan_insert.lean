-- Prove2me | solution 1 for Nikodym.MultiQuad.exists_add_mul_sqrt_of_mem_radSpan_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:12.821656+00:00
-- url     : https://prove2.me/submissions/e9f2696f-3652-4286-9c57-bf82f1a36260

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_f0.hex_75.Thm_Nikodym_MultiQuad_sqrtProd_insert

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution {s : Finset ℕ} {p : ℕ} {x : ℝ}
    (hx : x ∈ radSpan (insert p s)) :
    ∃ a ∈ radSpan s, ∃ b ∈ radSpan s, x = a + b * Real.sqrt p := by
  refine Submodule.span_induction (p := fun x _ ↦ ∃ a ∈ radSpan s, ∃ b ∈ radSpan s,
    x = a + b * Real.sqrt p) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨T, hT, rfl⟩
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT
    by_cases hpT : p ∈ T
    · have hT' : T.erase p ⊆ s := subset_insert_iff.1 hT
      refine ⟨0, (radSpan s).zero_mem, sqrtProd (T.erase p), sqrtProd_mem_radSpan hT', ?_⟩
      rw [zero_add, mul_comm, ← sqrtProd_insert (notMem_erase p T), insert_erase hpT]
    · refine ⟨sqrtProd T, sqrtProd_mem_radSpan ((subset_insert_iff_of_notMem hpT).1 hT), 0,
        (radSpan s).zero_mem, by ring⟩
  · exact ⟨0, (radSpan s).zero_mem, 0, (radSpan s).zero_mem, by ring⟩
  · rintro x y _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, (radSpan s).add_mem ha hc, b + d, (radSpan s).add_mem hb hd, by ring⟩
  · rintro q x _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨q • a, (radSpan s).smul_mem q ha, q • b, (radSpan s).smul_mem q hb, by
      simp only [Rat.smul_def]; ring⟩
end Nikodym.MultiQuad
