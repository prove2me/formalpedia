-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_gen_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:51:07.285627+00:00
-- url     : https://prove2.me/submissions/aa60327c-6011-4868-96b7-d2dc246da965

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_89.hex_c9.Thm_GlobalTheory_GeomPointSections_mem_wchart_comp
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_27.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {X X' Y Y' : Scheme.{0}}
variable {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
namespace GlobalTheory.GeomPointSections
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB)
    {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} (k : Y ⟶ Y') (hk : ∀ i, φ i = k ≫ φ' i ≫ F)
    (a : LB.Gen (LB.LinComb L' φ' ε)) (ha : a.IsGen) : ∃ t : LB.Gen (LB.LinComb L φ ε), t.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p q, r z ∈ LB.wchart L φ p → k (r z) ∈ LB.wchart L' φ' q →
        gm r z (LB.wchart L φ p) (t.s p) =
          pw w φ' ε (r ≫ k) z p q * gm (r ≫ k) z (LB.wchart L' φ' q) (a.s q) := by
  obtain rfl : φ = fun i => k ≫ φ' i ≫ F := funext hk
  obtain ⟨t, ht, hv⟩ := exists_up hw hL hL' a ha
  refine ⟨LB.pullGen L _ ε t k, DVR.pullGen_isGen _ _ _ t ht k, fun Z r z p q h₁ h₂ => ?_⟩
  exact (gm_pullGen L _ ε t k r z p h₁).trans
    (hv Z (r ≫ k) z p q ((mem_wchart_comp (fun i => φ' i ≫ F) k (r z) p).1 h₁) h₂)
end GlobalTheory.GeomPointSections
