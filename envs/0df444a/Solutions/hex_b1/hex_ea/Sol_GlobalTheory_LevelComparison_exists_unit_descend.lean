-- Prove2me | solution 1 for GlobalTheory.LevelComparison.exists_unit_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:11:12.372811+00:00
-- url     : https://prove2.me/submissions/6b3ff9ba-1e23-45f8-b647-7adbf59b0473

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_af.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourthSide
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariantStatement
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_FunDescent_exists_app_eq
import Theorems.hex_c7.hex_67.Thm_GlobalTheory_FunDescent_isUnit_of_isUnit_app
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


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
theorem _root_.solution [QuasiCompact q] (V : Y.Opens) (W : X.Opens) (hW : q ⁻¹ᵁ V ≤ W) (s : Γ(X, W)ˣ)
    (hs : ∀ (Z : Scheme.{0}) (g₁ g₂ : Z ⟶ X) (z : Z), g₁ ≫ q = g₂ ≫ q → q (g₂ z) ∈ V →
      gm g₁ z W s = gm g₂ z W s) :
    ∃ t : Γ(Y, V)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z), q (r z) ∈ V → gm (r ≫ q) z V t = gm r z W s := by
  obtain ⟨a, ha⟩ := FunDescent.exists_app_eq q V (res hW s).val (fun Z g₁ g₂ h₁ h₂ e => by
    have k : ∀ (g : Z ⟶ X) (h : ⊤ ≤ g ⁻¹ᵁ (q ⁻¹ᵁ V)) (z : Z),
        gm (𝟙 Z) z ⊤ (res h (pullU g _ (res hW s))) = gm g z W s := fun g h z =>
      (gm_res (𝟙 Z) z h trivial _).trans ((gm_pull (𝟙 Z) g z _ (h trivial) _).trans (by
        rw [Category.id_comp]; exact gm_res g z hW (h trivial) s))
    have : res h₁ (pullU g₁ _ (res hW s)) = res h₂ (pullU g₂ _ (res hW s)) := unit_ext fun z _ =>
      (k g₁ h₁ z).trans ((hs Z g₁ g₂ z e (h₂ trivial)).trans (k g₂ h₂ z).symm)
    exact congrArg Units.val this)
  obtain ⟨t, rfl⟩ := FunDescent.isUnit_of_isUnit_app q V a (ha ▸ (res hW s).isUnit)
  refine ⟨t, fun Z r z hz => ?_⟩
  have : pullU q V t = res hW s := Units.ext ha
  rw [← gm_pull r q z V hz, this]
  exact gm_res r z hW hz s
end GlobalTheory.LevelComparison
