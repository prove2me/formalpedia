-- Prove2me | solution 1 for GlobalTheory.LevelComparison.exists_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:05:44.496818+00:00
-- url     : https://prove2.me/submissions/6f802809-65e0-405c-8bad-8f6e90fb6dc1

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_af.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourthSide
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariantStatement
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Theorems.hex_85.hex_df.Thm_GlobalTheory_LevelComparison_germ_change
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_67.hex_eb.Thm_GlobalTheory_FourthSide_germ_change
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_FourthSide_gm_pull_g
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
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
variable {B B' G E : Scheme.{0}} {M : LB B} {M' : LB B'} {L L' : LB G} {p : E ⟶ B} {p' : E ⟶ B'} {f : E ⟶ G}
namespace GlobalTheory.LevelComparison
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB) (hL : L.IsLB) (hL' : L'.IsLB)
    {w : LB.Iso (L.pull f) (M.pull p)} {w' : LB.Iso (L'.pull f) (M'.pull p')}
    {wL : LB.Iso L' (L.pull (𝟙 G))} (hw : w.IsGen) (hw' : w'.IsGen) (hwL : wL.IsGen) :
    ∃ u : LB.Iso (M'.pull p') (M.pull p), u.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ E) (z : Z) (jM : M.ι) (jM' : M'.ι) (jL : L.ι) (jL' : L'.ι),
        p (r z) ∈ M.U jM → p' (r z) ∈ M'.U jM' → f (r z) ∈ L.U jL → f (r z) ∈ L'.U jL' →
        gw u r z jM (fun _ => jM') * gw w' r z jM' (fun _ => jL') =
          gw w r z jM (fun _ => jL) * gw wL (r ≫ f) z jL jL' := by
  rw [isGen_iff] at hw hw' hwL
  choose s hs using exists_unit hM hM' hL hL' hw hw' hwL
  refine ⟨⟨fun q => s (q.1 PUnit.unit) (q.2 PUnit.unit)⟩, (isGen_iff _).2 ?_,
    fun Z r z jM jM' jL jL' a₁ a₂ a₃ a₄ => ?_⟩
  · intro Z r z j j' k k' a₁ b₁ a₂ b₂
    obtain ⟨i, hi⟩ := exists_chart hL (f (r z))
    obtain ⟨l, hl⟩ := exists_chart hL' (f (r z))
    have a₂' := mem_pull.1 a₂
    have b₂' := mem_pull.1 b₂
    have c := germ_change hw hw' hwL r z j j' _ _ i i l l a₁ a₂' hi hl b₁ b₂' hi hl
    rw [← hs j _ Z r z i l a₁ a₂' hi hl, ← hs j' _ Z r z i l b₁ b₂' hi hl,
      ← FourthSide.gm_pull_g M' p' r z _ _ a₂' b₂'] at c
    exact c
  · exact (congrArg (· * gw w' r z jM' (fun _ => jL')) (hs jM jM' Z r z jL jL' a₁ a₂ a₃ a₄)).trans
      (inv_mul_cancel_right _ _)
end GlobalTheory.LevelComparison
