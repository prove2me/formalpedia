-- Prove2me | solution 1 for GlobalTheory.lbIso_of_chartPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:57.897604+00:00
-- url     : https://prove2.me/submissions/aac394c9-71ab-4f4b-b8d4-0c34259b8b64

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res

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
private theorem lbIso_of_chartPull_lemma {B B' : LB Y} (a : ChartPull B' B (𝟙 Y)) {y : Y} {p₁ q₁ : B.ι}
    {p₂ q₂ : B'.ι} (hp₁ : y ∈ B.U p₁) (hp₂ : y ∈ B'.U p₂) (hq₁ : y ∈ B.U q₁) (hq₂ : y ∈ B'.U q₂) :
    gm (𝟙 Y) y (B.U p₁ ⊓ B'.U p₂ ⊓ (B.U q₁ ⊓ B'.U q₂))
        (res (inf_le_inf inf_le_left inf_le_left : B.U p₁ ⊓ B'.U p₂ ⊓ (B.U q₁ ⊓ B'.U q₂) ≤ B.U p₁ ⊓ B.U q₁) (B.g p₁ q₁) *
          (res (inf_le_inf inf_le_right inf_le_right : B.U p₁ ⊓ B'.U p₂ ⊓ (B.U q₁ ⊓ B'.U q₂) ≤ B'.U p₂ ⊓ B'.U q₂)
            (B'.g p₂ q₂))⁻¹) =
      gm (𝟙 Y) y (B.U p₁ ⊓ B.U (a.idx p₂) ⊓ (B.U q₁ ⊓ B.U (a.idx q₂)))
        (res (inf_le_inf inf_le_left inf_le_left :
            B.U p₁ ⊓ B.U (a.idx p₂) ⊓ (B.U q₁ ⊓ B.U (a.idx q₂)) ≤ B.U p₁ ⊓ B.U q₁) (B.g p₁ q₁) *
          (res (inf_le_inf inf_le_right inf_le_right :
            B.U p₁ ⊓ B.U (a.idx p₂) ⊓ (B.U q₁ ⊓ B.U (a.idx q₂)) ≤ B.U (a.idx p₂) ⊓ B.U (a.idx q₂))
            (B.g (a.idx p₂) (a.idx q₂)))⁻¹) := by
  have hV : y ∈ B.U p₁ ⊓ B'.U p₂ ⊓ (B.U q₁ ⊓ B'.U q₂) := ⟨⟨hp₁, hp₂⟩, ⟨hq₁, hq₂⟩⟩
  have hW : y ∈ B.U p₁ ⊓ B.U (a.idx p₂) ⊓ (B.U q₁ ⊓ B.U (a.idx q₂)) := ⟨⟨hp₁, a.le p₂ hp₂⟩, ⟨hq₁, a.le q₂ hq₂⟩⟩
  rw [map_mul, map_mul, map_inv, map_inv, gm_res (𝟙 Y) y _ hV, gm_res (𝟙 Y) y _ hV, gm_res (𝟙 Y) y _ hW,
    gm_res (𝟙 Y) y _ hW, a.g y p₂ q₂ hp₂ hq₂]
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
theorem _root_.solution {B B' : LB Y} (a : ChartPull B' B (𝟙 Y)) (hB : B.IsLB) : LBIso B' B := by
  have cp : ChartPull (B.div B') (B.div B) (𝟙 Y) :=
    { idx := fun p => (p.1, a.idx p.2)
      le := fun p y hy => (show y ∈ B.U p.1 ⊓ B.U (a.idx p.2) from ⟨hy.1, a.le p.2 hy.2⟩)
      g := fun y p q hp hq => lbIso_of_chartPull_lemma a hp.1 hp.2 hq.1 hq.2 }
  obtain ⟨w, hw⟩ := lbIso_refl hB
  obtain ⟨t, ht⟩ := gen_chartPull cp w hw
  exact ⟨t, ht⟩
end GlobalTheory
