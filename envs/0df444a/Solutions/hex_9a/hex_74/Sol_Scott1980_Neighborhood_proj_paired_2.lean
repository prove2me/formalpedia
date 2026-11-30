-- Prove2me | solution 2 for Scott1980.Neighborhood.proj_paired
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:29:08.834277+00:00
-- url     : https://prove2.me/submissions/becd090b-aa09-426e-854d-0e8c302d2987

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Theorems.hex_85.hex_8e.Thm_P2M_Scott1980_Neighborhood_proj__comp_paired_2f141371fcb4
import Theorems.hex_62.hex_a9.Thm_P2M_Scott1980_Neighborhood_proj__comp_paired_3542b4f1be52


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
namespace Scott1980.Neighborhood
theorem _root_.solution (h₀ : ApproximableMap V₂ V₀) (h₁ : ApproximableMap V₂ V₁) :
    (proj₀ V₀ V₁).comp (paired h₀ h₁) = h₀ ∧ (proj₁ V₀ V₁).comp (paired h₀ h₁) = h₁ :=
  ⟨proj₀_comp_paired h₀ h₁, proj₁_comp_paired h₀ h₁⟩
end Scott1980.Neighborhood
