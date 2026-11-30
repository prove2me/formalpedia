-- Prove2me | solution 1 for GlobalTheory.lbIso_lbPow_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:50:59.740243+00:00
-- url     : https://prove2.me/submissions/3cf9140c-3102-421d-9ba7-15ce3dc3c128

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (hL : L.IsLB) (f : Y ⟶ X) (n : ℕ) : LBIso (lbPow (L.pull f) n) ((lbPow L n).pull f) := by
  have le : ∀ J : PUnit → (L.pull f).ι,
      (lbPow (L.pull f) n).U J ≤ (𝟙 Y) ⁻¹ᵁ ((lbPow L n).pull f).U (fun _ _ => J PUnit.unit PUnit.unit) :=
    fun J y hy => mem_pull.2 (mem_powChart.2 (mem_pull.1 (mem_powChart.1 hy)))
  have cp : ChartPull (lbPow (L.pull f) n) ((lbPow L n).pull f) (𝟙 Y) :=
    { idx := fun J _ _ => J PUnit.unit PUnit.unit
      le := le
      g := fun y J J' hJ hJ' => by
        have h₁ : (𝟙 Y ≫ f) y ∈ L.U (J PUnit.unit PUnit.unit) := mem_pull.1 (mem_powChart.1 hJ)
        have h₂ : (𝟙 Y ≫ f) y ∈ L.U (J' PUnit.unit PUnit.unit) := mem_pull.1 (mem_powChart.1 hJ')
        rw [gm_lbPow_g n (𝟙 Y) y J J' hJ hJ', gm_pull_g L f (𝟙 Y) y _ _ (mem_powChart.1 hJ) (mem_powChart.1 hJ'),
          gm_pull_g (lbPow L n) f (𝟙 Y) y _ _ (le J hJ) (le J' hJ'),
          gm_lbPow_g n (𝟙 Y ≫ f) y _ _ (mem_powChart.2 h₁) (mem_powChart.2 h₂)] }
  exact lbIso_of_chartPull cp (pull_isLB (isLB_lbPow hL n) f)
end GlobalTheory
