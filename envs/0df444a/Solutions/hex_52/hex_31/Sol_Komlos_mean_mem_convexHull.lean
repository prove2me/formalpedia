-- Prove2me | solution 1 for Komlos.mean_mem_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:34:18.465257+00:00
-- url     : https://prove2.me/submissions/5af8fe5d-5cd6-497b-8739-83a1a3100115

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Theorems.hex_be.hex_b5.Thm_Komlos_mass_eq_sum
public import Theorems.hex_85.hex_19.Thm_Komlos_mean_eq_sum

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution [AddCommGroup E] [Module ℝ E] {S : E →₀ ℝ} (hS : IsDist S)
    {s : Finset E} (h : S.support ⊆ s) : mean S ∈ convexHull ℝ (s : Set E) := by
  refine Finset.mem_convexHull'.2 ⟨S, ?_, ?_, (mean_eq_sum h).symm⟩
  · intro x _
    exact hS.nonneg x
  · rw [← mass_eq_sum h, hS.mass_eq]
end Komlos
