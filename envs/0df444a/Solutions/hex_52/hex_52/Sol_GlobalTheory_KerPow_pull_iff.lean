-- Prove2me | solution 1 for GlobalTheory.KerPow.pull_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:42:44.815725+00:00
-- url     : https://prove2.me/submissions/f3f8edf1-c28b-4fda-a7c6-287bb7f32143

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Theorems.hex_9d.hex_6a.Thm_GlobalTheory_KerPow_gen_transfer
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KerPow
variable {X Y Y' B B' : Scheme.{0}} {L : LB X} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K'']
namespace GlobalTheory.KerPow
theorem _root_.solution (φ : K → (Y ⟶ X)) (ε : K → ℤ) (h : Y' ⟶ Y) :
    (∃ c : LB.Gen ((LB.LinComb L φ ε).pull h), c.IsGen) ↔ HasGen L (fun k => h ≫ φ k) ε := by
  have key : ∀ (y : Y') (i j : K → L.ι), h y ∈ LB.wchart L φ i → h y ∈ LB.wchart L φ j →
      gm (𝟙 Y') y (LB.wchart L (fun k => h ≫ φ k) i ⊓ LB.wchart L (fun k => h ≫ φ k) j)
        ((LB.LinComb L (fun k => h ≫ φ k) ε).g i j) =
      gm (𝟙 Y') y (((LB.LinComb L φ ε).pull h).U (fun _ => i) ⊓ ((LB.LinComb L φ ε).pull h).U (fun _ => j))
        (((LB.LinComb L φ ε).pull h).g (fun _ => i) (fun _ => j)) := by
    intro y i j hi hj
    refine (gm_linComb L (fun k => h ≫ φ k) ε (𝟙 Y') y i j
      (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hi k) (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hj k)).trans ?_
    refine Eq.trans ?_ (gm_pull_g (LB.LinComb L φ ε) h (𝟙 Y') y (fun _ => i) (fun _ => j)
      (mem_pull.2 hi) (mem_pull.2 hj)).symm
    refine Eq.trans ?_ (gm_linComb L φ ε (𝟙 Y' ≫ h) y i j hi hj).symm
    simp only [Category.assoc]
  constructor
  · refine gen_transfer (M := (LB.LinComb L φ ε).pull h) (M' := LB.LinComb L (fun k => h ≫ φ k) ε)
      (fun j _ => j) (fun j y hy => mem_pull.2 (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k)) ?_
    intro i j y hi hj
    exact key y i j (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hi k) (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hj k)
  · refine gen_transfer (M' := (LB.LinComb L φ ε).pull h) (M := LB.LinComb L (fun k => h ≫ φ k) ε)
      (fun J => J PUnit.unit) (fun J y hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 (mem_pull.1 hy) k) ?_
    intro i j y hi hj
    exact (key y (i PUnit.unit) (j PUnit.unit) (mem_pull.1 hi) (mem_pull.1 hj)).symm
end GlobalTheory.KerPow
