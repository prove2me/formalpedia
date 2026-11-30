-- Prove2me | solution 1 for GlobalTheory.LevelComparison.germ_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:10:08.353998+00:00
-- url     : https://prove2.me/submissions/6c534415-d1fd-4d02-8dc9-3f392f4793d1

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_af.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourthSide
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariantStatement
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_FourthSide_gm_pull_g
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LevelComparison
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {B B' G E : Scheme.{0}} {M : LB B} {M' : LB B'} {L L' : LB G} {p : E ⟶ B} {p' : E ⟶ B'} {f : E ⟶ G}
namespace GlobalTheory.LevelComparison
theorem _root_.solution {w : LB.Iso (L.pull f) (M.pull p)} {w' : LB.Iso (L'.pull f) (M'.pull p')}
    {wL : LB.Iso L' (L.pull (𝟙 G))} (hw : PGen w) (hw' : PGen w') (hwL : PGen wL)
    {Z : Scheme.{0}} (r : Z ⟶ E) (z : Z) (jM kM : M.ι) (jM' kM' : M'.ι) (jL kL : L.ι) (jL' kL' : L'.ι)
    (a₁ : p (r z) ∈ M.U jM) (a₂ : p' (r z) ∈ M'.U jM') (a₃ : f (r z) ∈ L.U jL)
    (a₄ : f (r z) ∈ L'.U jL') (b₁ : p (r z) ∈ M.U kM) (b₂ : p' (r z) ∈ M'.U kM')
    (b₃ : f (r z) ∈ L.U kL) (b₄ : f (r z) ∈ L'.U kL') :
    germ w w' wL r z jM jM' jL jL' =
      gm (r ≫ p) z _ (M.g jM kM) * (gm (r ≫ p') z _ (M'.g jM' kM'))⁻¹ * germ w w' wL r z kM kM' kL kL' := by
  have a := hw Z r z jM kM (fun _ => jL) (fun _ => kL) a₁ b₁ (mem_pull.2 a₃) (mem_pull.2 b₃)
  have b := hwL Z (r ≫ f) z jL kL jL' kL' a₃ b₃ a₄ b₄
  have c := hw' Z r z jM' kM' (fun _ => jL') (fun _ => kL') a₂ b₂ (mem_pull.2 a₄) (mem_pull.2 b₄)
  rw [FourthSide.gm_pull_g L f r z jL kL a₃ b₃] at a
  rw [FourthSide.gm_pull_g L' f r z jL' kL' a₄ b₄] at c
  rw [Category.comp_id] at b
  unfold germ
  rw [a, b, c]
  generalize gm (r ≫ p) z _ (M.g jM kM) = A
  generalize gm (r ≫ f) z _ (L.g jL kL) = C
  generalize gm (r ≫ p') z _ (M'.g jM' kM') = A'
  generalize gm (r ≫ f) z _ (L'.g jL' kL') = C'
  generalize gw w r z kM (fun _ => kL) = P
  generalize gw wL (r ≫ f) z kL kL' = Q
  generalize gw w' r z kM' (fun _ => kL') = R
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.LevelComparison
