-- Prove2me | solution 3 for Scott1980.Neighborhood.Theorem51.var_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:22:11.505041+00:00
-- url     : https://prove2.me/submissions/d7179236-e6b7-4e50-a9f1-a17b5d240a7d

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
    (proj₁ V₀ V₁).toElementMap (pair x y) = y := by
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
