-- Prove2me | solution 1 for NUS.sym2_mem_image_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:45:03.36651+00:00
-- url     : https://prove2.me/submissions/c63c1abc-25d7-4b4d-835b-e235ec84ce23

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]
namespace NUS
theorem _root_.solution (H : Finset V) (z : Sym2 V) (h : ∀ v ∈ z, v ∈ H) :
    z ∈ (H ×ˢ H).image (fun p : V × V => s(p.1, p.2)) := by
  induction z using Sym2.inductionOn with
  | hf x y =>
    refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨h x (Sym2.mem_mk_left x y), h y (Sym2.mem_mk_right x y)⟩
end NUS
