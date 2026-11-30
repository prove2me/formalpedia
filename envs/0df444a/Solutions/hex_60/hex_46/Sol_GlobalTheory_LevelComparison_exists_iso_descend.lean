-- Prove2me | solution 1 for GlobalTheory.LevelComparison.exists_iso_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:41:07.926633+00:00
-- url     : https://prove2.me/submissions/2d86ae1b-d54b-4766-bb2b-9e16b2cb4781

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_af.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourthSide
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariantStatement
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Theorems.hex_72.hex_3a.Thm_GlobalTheory_LevelComparison_unit_ext_of_flat
import Theorems.hex_b1.hex_ea.Thm_GlobalTheory_LevelComparison_exists_unit_descend
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_FourthSide_gm_pull_g
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_2a.hex_a0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull__6a8fb3a1b1a4
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b2.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div_g
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
variable {X Y : Scheme.{0}} (q : X ⟶ Y) [Flat q] [Surjective q]
namespace GlobalTheory.LevelComparison
theorem _root_.solution [QuasiCompact q] {B B' : Scheme.{0}} {M : LB B} {M' : LB B'} (a : Y ⟶ B') (b : Y ⟶ B)
    {p : X ⟶ B} {p' : X ⟶ B'} (hp : p = q ≫ b) (hp' : p' = q ≫ a) (u : LB.Iso (M'.pull p') (M.pull p))
    (hu : u.IsGen)
    (hinv : ∀ (Z : Scheme.{0}) (g₁ g₂ : Z ⟶ X) (z : Z) (j : M.ι) (j' : M'.ι), g₁ ≫ q = g₂ ≫ q →
      p (g₂ z) ∈ M.U j → p' (g₂ z) ∈ M'.U j' → gw u g₁ z j (fun _ => j') = gw u g₂ z j (fun _ => j')) :
    ∃ v : LB.Iso (M'.pull a) (M.pull b), v.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (j : M.ι) (j' : M'.ι), p (r z) ∈ M.U j → p' (r z) ∈ M'.U j' →
        gw v (r ≫ q) z j (fun _ => j') = gw u r z j (fun _ => j') := by
  subst hp hp'
  rw [isGen_iff] at hu
  have key : ∀ (j : M.ι) (j' : M'.ι), ∃ t : Γ(Y, (M.pull b).U (fun _ => j) ⊓ (M'.pull a).U (fun _ => j'))ˣ,
      ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z), q (r z) ∈ (M.pull b).U (fun _ => j) ⊓ (M'.pull a).U (fun _ => j') →
        gm (r ≫ q) z _ t = gw u r z j (fun _ => j') := fun j j' =>
    exists_unit_descend q ((M.pull b).U (fun _ => j) ⊓ (M'.pull a).U (fun _ => j'))
      ((M.pull (q ≫ b)).U (fun _ => j) ⊓ (M'.pull (q ≫ a)).U (fun _ => j'))
      (fun x hx => ⟨mem_pull₂.2 (mem_pull.1 hx.1), mem_pull₂.2 (mem_pull.1 hx.2)⟩)
      (u.s (fun _ => j, fun _ => j'))
      (fun Z g₁ g₂ z e hz => hinv Z g₁ g₂ z j j' e (mem_pull.1 hz.1) (mem_pull.1 hz.2))
  choose t ht using key
  refine ⟨⟨fun k => t (k.1 PUnit.unit) (k.2 PUnit.unit)⟩, ?_,
    fun Z r z j j' h h' => ht j j' Z r z ⟨mem_pull.2 h, mem_pull.2 h'⟩⟩
  rintro ⟨J, K⟩ ⟨J', K'⟩
  apply unit_ext_of_flat q
  intro x hx
  have hj := mem_pull.1 hx.1.1
  have hj' := mem_pull.1 hx.2.1
  have hk := mem_pull.1 hx.1.2
  have hk' := mem_pull.1 hx.2.2
  have c := hu _ (𝟙 X) x (J PUnit.unit) (J' PUnit.unit) (fun _ => K PUnit.unit) (fun _ => K' PUnit.unit) hj hj'
    (mem_pull₂.2 hk) (mem_pull₂.2 hk')
  have t₁ := ht (J PUnit.unit) (K PUnit.unit) X (𝟙 X) x ⟨mem_pull.2 hj, mem_pull.2 hk⟩
  have t₂ := ht (J' PUnit.unit) (K' PUnit.unit) X (𝟙 X) x ⟨mem_pull.2 hj', mem_pull.2 hk'⟩
  have g₁ := FourthSide.gm_pull_g M' (q ≫ a) (𝟙 X) x _ _ hk hk'
  have g₂ := FourthSide.gm_pull_g M' a q x _ _ hk hk'
  have g₃ := gm_div_g (L := M) (L' := M'.pull a) (F := b) q x (J PUnit.unit) (J' PUnit.unit)
    (fun _ => K PUnit.unit) (fun _ => K' PUnit.unit) hj hj' (mem_pull.2 hk) (mem_pull.2 hk')
  rw [Category.id_comp] at t₁ t₂ g₁ c
  rw [← t₁, ← t₂, g₁, ← g₂, ← g₃] at c
  exact (gm_res _ x _ hx _).trans (c.trans ((map_mul _ _ _).trans (congrArg _ (gm_res _ x _ hx _))).symm)
end GlobalTheory.LevelComparison
