-- Prove2me | solution 1 for GlobalTheory.LevelComparison.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:46:38.351905+00:00
-- url     : https://prove2.me/submissions/3aca166d-b98e-4e81-8a5d-c0cf6385d243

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
import Theorems.hex_67.hex_eb.Thm_GlobalTheory_FourthSide_germ_change
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
    {wL : LB.Iso L' (L.pull (𝟙 G))} (hw : PGen w) (hw' : PGen w') (hwL : PGen wL) (jM : M.ι) (jM' : M'.ι) :
    ∃ s : Γ(E, (M.pull p).U (fun _ => jM) ⊓ (M'.pull p').U (fun _ => jM'))ˣ,
      ∀ (Z : Scheme.{0}) (r : Z ⟶ E) (z : Z) (jL : L.ι) (jL' : L'.ι), p (r z) ∈ M.U jM →
        p' (r z) ∈ M'.U jM' → f (r z) ∈ L.U jL → f (r z) ∈ L'.U jL' →
        gm r z _ s = germ w w' wL r z jM jM' jL jL' := by
  obtain ⟨W, hW⟩ : ∃ W : L.ι × L'.ι → E.Opens, ∀ i x, x ∈ W i ↔
      p x ∈ M.U jM ∧ p' x ∈ M'.U jM' ∧ f x ∈ L.U i.1 ∧ f x ∈ L'.U i.2 :=
    ⟨fun i => p ⁻¹ᵁ M.U jM ⊓ (p' ⁻¹ᵁ M'.U jM' ⊓ (f ⁻¹ᵁ L.U i.1 ⊓ f ⁻¹ᵁ L'.U i.2)), fun _ _ => Iff.rfl⟩
  have l₀ : ∀ i, W i ≤ (M.pull p).U (fun _ => jM) ⊓ (M'.pull p').U (fun _ => jM') := fun i x hx =>
    ⟨mem_pull.2 ((hW i x).1 hx).1, mem_pull.2 ((hW i x).1 hx).2.1⟩
  have l₁ : ∀ i, W i ≤ (M.pull p).U (fun _ => jM) ⊓ (L.pull f).U (fun _ => i.1) := fun i x hx =>
    ⟨mem_pull.2 ((hW i x).1 hx).1, mem_pull.2 ((hW i x).1 hx).2.2.1⟩
  have l₂ : ∀ i, W i ≤ f ⁻¹ᵁ ((L.pull (𝟙 G)).U (fun _ => i.1) ⊓ L'.U i.2) := fun i x hx =>
    ⟨mem_pull.2 ((hW i x).1 hx).2.2.1, ((hW i x).1 hx).2.2.2⟩
  have l₃ : ∀ i, W i ≤ (M'.pull p').U (fun _ => jM') ⊓ (L'.pull f).U (fun _ => i.2) := fun i x hx =>
    ⟨mem_pull.2 ((hW i x).1 hx).2.1, mem_pull.2 ((hW i x).1 hx).2.2.2⟩
  obtain ⟨u, hu⟩ : ∃ u : ∀ i, Γ(E, W i)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ E) (z : Z) (i : L.ι × L'.ι), r z ∈ W i →
      gm r z (W i) (u i) = germ w w' wL r z jM jM' i.1 i.2 :=
    ⟨fun i => res (l₁ i) (w.s (fun _ => jM, fun _ => i.1)) *
        res (l₂ i) (pullU f _ (wL.s (fun _ => i.1, i.2))) * (res (l₃ i) (w'.s (fun _ => jM', fun _ => i.2)))⁻¹,
      fun Z r z i hz => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·)
        (gm_res r z (l₁ i) hz _) ((gm_res r z (l₂ i) hz _).trans (gm_pull r f z _ (l₂ i hz) _))))
        ((map_inv _ _).trans (congrArg (·⁻¹) (gm_res r z (l₃ i) hz _))))⟩
  obtain ⟨s, hs⟩ := glue_unit _ W l₀ (fun x hx => by
      obtain ⟨i, hi⟩ := exists_chart hL (f x)
      obtain ⟨j, hj⟩ := exists_chart hL' (f x)
      exact Opens.mem_iSup.2 ⟨(i, j), (hW (i, j) x).2 ⟨mem_pull.1 hx.1, mem_pull.1 hx.2, hi, hj⟩⟩) u
    (fun i i' x hx => by
      have h₁ := (hW i x).1 hx.1
      have h₂ := (hW i' x).1 hx.2
      have k := germ_change hw hw' hwL (𝟙 E) x jM jM jM' jM' i.1 i'.1 i.2 i'.2 h₁.1 h₁.2.1 h₁.2.2.1
        h₁.2.2.2 h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
      rw [gm_self hM (𝟙 E ≫ p) x h₁.1, gm_self hM' (𝟙 E ≫ p') x h₁.2.1, inv_one, _root_.one_mul,
        _root_.one_mul] at k
      exact (hu _ (𝟙 E) x i hx.1).trans (k.trans (hu _ (𝟙 E) x i' hx.2).symm))
  refine ⟨s, fun Z r z jL jL' a₁ a₂ a₃ a₄ => ?_⟩
  have hz := (hW (jL, jL') (r z)).2 ⟨a₁, a₂, a₃, a₄⟩
  exact (gm_res r z (l₀ (jL, jL')) hz s).symm.trans
    ((congrArg (gm r z (W (jL, jL'))) (hs (jL, jL'))).trans (hu Z r z (jL, jL') hz))
end GlobalTheory.LevelComparison
