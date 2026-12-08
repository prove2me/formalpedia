-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise510.smash_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:33.292484+00:00
-- url     : https://prove2.me/submissions/5c4951c7-7e6b-45c8-bd65-95ce56aad1c2

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
theorem solution {W : Set (α ⊕ β)} :
    (smash V₀ V₁).mem W ↔
      W = prodNbhd V₀.master V₁.master ∨ SmashProper V₀ V₁ W := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold smash; try unfold mem; try unfold prodNbhd; first | rfl | ring | abel | norm_num | simp_all | grind)
