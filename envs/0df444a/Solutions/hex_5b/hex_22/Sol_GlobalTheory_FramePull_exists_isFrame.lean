-- Prove2me | solution 1 for GlobalTheory.FramePull.exists_isFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:08:45.865323+00:00
-- url     : https://prove2.me/submissions/01b6b033-0027-4af4-9b0f-6538a3901f5a

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Theorems.hex_b9.hex_04.Thm_GlobalTheory_FramePull_exists_thr_down
import Theorems.hex_af.hex_9a.Thm_GlobalTheory_FramePull_exists_cmp
import Theorems.hex_93.hex_3e.Thm_GlobalTheory_FramePull_cmp_comm
import Theorems.hex_6b.hex_08.Thm_GlobalTheory_FramePull_lin_one_down
import Theorems.hex_6d.hex_7d.Thm_GlobalTheory_FramePull_basis_down
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S Z : Scheme.{0}} {G₀ : Over S} {G : Over Z} {L₀ : LB G₀.left} {L : LB G.left} {F : G.left ⟶ G₀.left}
  {π : Z ⟶ S} {N : ℕ}
variable {w : LB.Iso L (L₀.pull F)}
namespace GlobalTheory.FramePull
theorem _root_.solution (hF : IsPullback F G.hom G₀.hom π) (hw : w.IsGen) (hL₀ : L₀.IsLB) (hL : L.IsLB)
    {R₁ R : Type} [CommRing R₁] [IsDomain R₁] [CommRing R] [IsDomain R] (g : R₁ →+* R)
    (gam : FractionRing R₁ →+* FractionRing R) (hg : ∀ r, gam (algebraMap R₁ _ r) = algebraMap R _ (g r))
    (x₁ : Sp (FractionRing R₁) ⟶ S) (x : Sp (FractionRing R) ⟶ Z) (hx : x ≫ π = spMap gam ≫ x₁) {n : ℕ}
    (f₁ : Fin n → LB.Sec (LPow G₀ L₀ (N : ℤ) (Over.mk x₁))) (H : IsFrame G₀ L₀ N x₁ f₁) :
    ∃ f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x)), IsFrame G L N x f := by
  obtain ⟨Φ, a₁, a₂⟩ := exists_cmp hF (T := Over.mk x) (T₀ := Over.mk x₁) (spMap gam) hx.symm
  choose f hf using fun i => exists_thr_down hw hL₀ hL a₂ (f₁ i)
  refine ⟨f, fun W _ _ _ hW φ gam' hg' χ h => ?_⟩
  have e : spMap (gam'.comp gam) = spMap gam' ≫ spMap gam := Spec.map_comp _ _
  have h₀ : spMap (gam'.comp gam) ≫ x₁ = jK W ≫ χ ≫ π := by
    rw [e, Category.assoc, ← hx, reassoc_of% h]
  obtain ⟨b₀, hb₀, hs⟩ := H W hW (φ.comp g) (gam'.comp gam) (fun r => (congrArg gam' (hg r)).trans (hg' _)) (χ ≫ π) h₀
  obtain ⟨Φ₁, b₁, b₂⟩ := exists_cmp hF (T := Over.mk χ) (T₀ := Over.mk (χ ≫ π)) (𝟙 (Sp W)) (Category.id_comp _)
  obtain ⟨Φ₂, c₁, c₂⟩ := exists_cmp hF (T := Over.mk (jK W ≫ χ)) (T₀ := Over.mk (jK W ≫ χ ≫ π)) (𝟙 (Sp (FractionRing W)))
    ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  choose b hb using fun i => exists_thr_down hw hL₀ hL b₂ (b₀ i)
  refine ⟨b, basis_down hF hw hL₀ hL χ (b₁.trans (Category.comp_id _)) b₂ hb hb₀, fun i => ?_⟩
  obtain ⟨s₀, k₁, k₂⟩ := hs i
  obtain ⟨s, hs⟩ := exists_thr_down hw hL₀ hL c₂ s₀
  exact ⟨s, lin_one_down hL₀ (cmp_comm a₁ a₂ c₁ c₂ ((Category.id_comp _).trans e)) (hf i) hs k₁,
    lin_one_down hL₀ (cmp_comm b₁ b₂ c₁ c₂ ((Category.id_comp _).trans (Category.comp_id _).symm)) (hb i) hs k₂⟩
end GlobalTheory.FramePull
