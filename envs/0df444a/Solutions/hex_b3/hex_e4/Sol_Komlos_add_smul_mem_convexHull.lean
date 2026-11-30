-- Prove2me | solution 1 for Komlos.add_smul_mem_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:13:07.426862+00:00
-- url     : https://prove2.me/submissions/4e288d49-66da-4e5a-ab33-318fc1cd058a

module
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Definitions.hex_d5.hex_32.Def_Komlos_Pullback

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
namespace Komlos
theorem _root_.solution {s : Set E} {x v : E} (h₁ : x - v ∈ s) (h₂ : x + v ∈ s) {c : ℝ}
    (hc : |c| ≤ 1) : x + c • v ∈ convexHull ℝ s := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  convert (convex_convexHull ℝ s).add_smul_sub_mem (subset_convexHull ℝ s h₁)
    (subset_convexHull ℝ s h₂) (t := (1 + c) / 2) ⟨by linarith, by linarith⟩ using 1
  module
end Komlos
