-- Prove2me | solution 3 for Scott1980.Neighborhood.Theorem51.var_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:21.659499+00:00
-- url     : https://prove2.me/submissions/0c70a391-78c1-4d5f-bc54-316b05b66d98

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51
theorem solution (x : V₀.Element) (y : V₁.Element) :
    (proj₀ V₀ V₁).toElementMap (pair x y) = x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toElementMap; try unfold pair; first | rfl | simp_all | ring | omega | grind | aesop)
