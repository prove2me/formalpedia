-- Prove2me | solution 1 for GlobalTheory.lbIso_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:42:38.085444+00:00
-- url     : https://prove2.me/submissions/23ef1a1a-e790-4be2-a590-176c825bb2ff

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
section ChartSec
variable {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y}
private theorem lbIso_g_cocycle_on_inter_of_pairs (hA : A.IsLB) (p₁ p₂ q₁ q₂ : A.ι) :
    res (inf_le_left : A.U p₁ ⊓ A.U p₂ ⊓ (A.U q₁ ⊓ A.U q₂) ≤ A.U p₁ ⊓ A.U p₂) (A.g p₁ p₂) =
      res (inf_le_inf inf_le_left inf_le_left : A.U p₁ ⊓ A.U p₂ ⊓ (A.U q₁ ⊓ A.U q₂) ≤ A.U p₁ ⊓ A.U q₁) (A.g p₁ q₁) *
        (res (inf_le_inf inf_le_right inf_le_right : A.U p₁ ⊓ A.U p₂ ⊓ (A.U q₁ ⊓ A.U q₂) ≤ A.U p₂ ⊓ A.U q₂)
          (A.g p₂ q₂))⁻¹ *
      res (inf_le_right : A.U p₁ ⊓ A.U p₂ ⊓ (A.U q₁ ⊓ A.U q₂) ≤ A.U q₁ ⊓ A.U q₂) (A.g q₁ q₂) := by
  refine unit_ext fun y hy => ?_
  rw [map_mul, map_mul, map_inv, gm_res (𝟙 Y) y _ hy, gm_res (𝟙 Y) y _ hy, gm_res (𝟙 Y) y _ hy,
    gm_res (𝟙 Y) y _ hy]
  have c₁ := gm_cocycle hA (𝟙 Y) y hy.1.1 hy.2.1 hy.2.2
  have c₂ := gm_cocycle hA (𝟙 Y) y hy.1.1 hy.1.2 hy.2.2
  rw [eq_mul_inv_of_mul_eq c₂, ← c₁, mul_right_comm]
end ChartSec
section Pull
variable {L : LB X}
variable {K K' : Type} [Fintype K] [Fintype K']
end Pull
section Pow
variable {L : LB X} {l m n : ℕ}
end Pow
section PowCharts
variable {L : LB X} {m n : ℕ}
end PowCharts
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y}
namespace GlobalTheory
theorem _root_.solution (hA : A.IsLB) : LBIso A A := ⟨⟨fun p => A.g p.1 p.2⟩, fun p q => lbIso_g_cocycle_on_inter_of_pairs hA p.1 p.2 q.1 q.2⟩
end GlobalTheory
