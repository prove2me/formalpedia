-- Prove2me | solution 1 for GlobalTheory.lbIso_lbPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:57:08.83621+00:00
-- url     : https://prove2.me/submissions/0a088058-fe29-4789-b916-547bc1eff9a9

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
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
private theorem lbIso_lbPow_lemma {M : LB X} (n : ℕ) (P₁ Q₁ : PUnit → M.ι) (P₂ Q₂ : PUnit → L.ι)
    (uP : Γ(X, M.U (P₁ PUnit.unit) ⊓ L.U (P₂ PUnit.unit))ˣ) (uQ : Γ(X, M.U (Q₁ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit))ˣ)
    (hu : res (inf_le_left : M.U (P₁ PUnit.unit) ⊓ L.U (P₂ PUnit.unit) ⊓ (M.U (Q₁ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit)) ≤
          M.U (P₁ PUnit.unit) ⊓ L.U (P₂ PUnit.unit)) uP =
        res (inf_le_inf inf_le_left inf_le_left : M.U (P₁ PUnit.unit) ⊓ L.U (P₂ PUnit.unit) ⊓
            (M.U (Q₁ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit)) ≤ M.U (P₁ PUnit.unit) ⊓ M.U (Q₁ PUnit.unit))
          (M.g (P₁ PUnit.unit) (Q₁ PUnit.unit)) *
          (res (inf_le_inf inf_le_right inf_le_right : M.U (P₁ PUnit.unit) ⊓ L.U (P₂ PUnit.unit) ⊓
            (M.U (Q₁ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit)) ≤ L.U (P₂ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit))
            (L.g (P₂ PUnit.unit) (Q₂ PUnit.unit)))⁻¹ *
        res (inf_le_right : M.U (P₁ PUnit.unit) ⊓ L.U (P₂ PUnit.unit) ⊓ (M.U (Q₁ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit)) ≤
          M.U (Q₁ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit)) uQ)
    (leP : (lbPow M n).U P₁ ⊓ (lbPow L n).U P₂ ≤ M.U (P₁ PUnit.unit) ⊓ L.U (P₂ PUnit.unit))
    (leQ : (lbPow M n).U Q₁ ⊓ (lbPow L n).U Q₂ ≤ M.U (Q₁ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit)) :
    res (inf_le_left : (lbPow M n).U P₁ ⊓ (lbPow L n).U P₂ ⊓ ((lbPow M n).U Q₁ ⊓ (lbPow L n).U Q₂) ≤
        (lbPow M n).U P₁ ⊓ (lbPow L n).U P₂) (res leP uP ^ n) =
      res (inf_le_inf inf_le_left inf_le_left : (lbPow M n).U P₁ ⊓ (lbPow L n).U P₂ ⊓
          ((lbPow M n).U Q₁ ⊓ (lbPow L n).U Q₂) ≤ (lbPow M n).U P₁ ⊓ (lbPow M n).U Q₁) ((lbPow M n).g P₁ Q₁) *
        (res (inf_le_inf inf_le_right inf_le_right : (lbPow M n).U P₁ ⊓ (lbPow L n).U P₂ ⊓
          ((lbPow M n).U Q₁ ⊓ (lbPow L n).U Q₂) ≤ (lbPow L n).U P₂ ⊓ (lbPow L n).U Q₂) ((lbPow L n).g P₂ Q₂))⁻¹ *
      res (inf_le_right : (lbPow M n).U P₁ ⊓ (lbPow L n).U P₂ ⊓ ((lbPow M n).U Q₁ ⊓ (lbPow L n).U Q₂) ≤
        (lbPow M n).U Q₁ ⊓ (lbPow L n).U Q₂) (res leQ uQ ^ n) := by
  refine unit_ext fun y hy => ?_
  have hy₁ : y ∈ (lbPow M n).U P₁ ⊓ (lbPow L n).U P₂ := hy.1
  have hy₂ : y ∈ (lbPow M n).U Q₁ ⊓ (lbPow L n).U Q₂ := hy.2
  have hPQ : y ∈ M.U (P₁ PUnit.unit) ⊓ L.U (P₂ PUnit.unit) ⊓ (M.U (Q₁ PUnit.unit) ⊓ L.U (Q₂ PUnit.unit)) :=
    ⟨leP hy₁, leQ hy₂⟩
  have hM₁ : y ∈ (lbPow M n).U P₁ := hy₁.1
  have hM₂ : y ∈ (lbPow M n).U Q₁ := hy₂.1
  have hL₁ : y ∈ (lbPow L n).U P₂ := hy₁.2
  have hL₂ : y ∈ (lbPow L n).U Q₂ := hy₂.2
  have e := congrArg (gm (𝟙 X) y _) hu
  rw [map_mul, map_mul, map_inv, gm_res (𝟙 X) y _ hPQ, gm_res (𝟙 X) y _ hPQ, gm_res (𝟙 X) y _ hPQ,
    gm_res (𝟙 X) y _ hPQ] at e
  rw [map_mul, map_mul, map_inv, gm_res (𝟙 X) y _ hy, gm_res (𝟙 X) y _ hy, gm_res (𝟙 X) y _ hy,
    gm_res (𝟙 X) y _ hy, map_pow, map_pow, gm_res (𝟙 X) y _ hy₁, gm_res (𝟙 X) y _ hy₂,
    gm_lbPow_g n (𝟙 X) y P₁ Q₁ hM₁ hM₂, gm_lbPow_g n (𝟙 X) y P₂ Q₂ hL₁ hL₂, e, mul_pow, mul_pow, inv_pow]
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
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution {M : LB X} (H : LBIso L M) (n : ℕ) : LBIso (lbPow L n) (lbPow M n) := by
  obtain ⟨w, hw⟩ := H
  have le : ∀ P : (PUnit → M.ι) × (PUnit → L.ι),
      (lbPow M n).U P.1 ⊓ (lbPow L n).U P.2 ≤ M.U (P.1 PUnit.unit) ⊓ L.U (P.2 PUnit.unit) :=
    fun P y hy => ⟨mem_powChart.1 hy.1, mem_powChart.1 hy.2⟩
  exact ⟨⟨fun P => res (le P) (w.s (P.1 PUnit.unit, P.2 PUnit.unit)) ^ n⟩, fun P Q =>
    lbIso_lbPow_lemma n P.1 Q.1 P.2 Q.2 (w.s (P.1 PUnit.unit, P.2 PUnit.unit)) (w.s (Q.1 PUnit.unit, Q.2 PUnit.unit))
      (hw (P.1 PUnit.unit, P.2 PUnit.unit) (Q.1 PUnit.unit, Q.2 PUnit.unit)) (le P) (le Q)⟩
end GlobalTheory
