-- Prove2me | solution 1 for GlobalTheory.UU.ProdTransl.prodExp_of_normAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:28:36.473567+00:00
-- url     : https://prove2.me/submissions/b2e36149-7a80-4288-b3c9-342e9d765269

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubNDescentTelescope
import Definitions.hex_02.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompOneLeft
import Definitions.hex_8d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLimitUnit
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionTranslateTorus
import Definitions.hex_7b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProdExpOppositeTranslates
import Theorems.hex_27.hex_18.Thm_GlobalTheory_UU_ProdTransl_comp_inv_pow
import Theorems.hex_b8.hex_3c.Thm_GlobalTheory_UU_ProdTransl_value_identity
import Theorems.hex_db.hex_cf.Thm_GlobalTheory_UU_ProdTransl_exists_prod
import Theorems.hex_62.hex_1e.Thm_GlobalTheory_TorusCoord_im_mul
import Theorems.hex_d6.hex_38.Thm_GlobalTheory_UU_expansion_translate_torus
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ProdTransl
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.UU.ProdTransl
theorem _root_.solution (hG : GlobalFnsSt) (U : PreU I D A G) {W : Type} [CommRing W] [Algebra R W]
    (a a' : Multiplicative D.X →* Wˣ) (x : TA R W ⟶ G) (k : ℕ) (hx : U.TorPt a x) (hx' : U.TorPt a' (x ^ k)⁻¹)
    (ν) (hν : U.NormAt x ν) (ν') (hν' : U.NormAt (x ^ k)⁻¹ ν')
    (σ : U.SecGT (TA R W) k) (ϑ : U.SecGT (TA R W) 1) (f) (g) (hf : U.ExpT (TA R W) k σ f)
    (hg : U.ExpT (TA R W) 1 ϑ g) :
    ∃ τ : U.SecGT (TA R W) (k + 1), U.ProdExp (TA R W) (twist a f) (twist a' g) τ := by
  obtain ⟨τ, hτ⟩ := exists_prod U.P.c x k σ ϑ ν hν.1 ν' hν'.1
  refine ⟨τ, fun e => ?_⟩
  obtain ⟨s, hs⟩ := expansion_translate_torus hG R I D A G U W a x hx k σ f hf e
  obtain ⟨s', hs'⟩ := expansion_translate_torus hG R I D A G U W a' _ hx' 1 ϑ g hg e
  refine ⟨s, s', fun Z y rG rB h₁ h₂ h₃ z JG J hJG hJ => ?_⟩
  let T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) := Over.mk (y ≫ (thickObj R I e G).hom)
  let yo : T ⟶ thickObj R I e G := Over.homMk y rfl
  have hb : rG ≫ (TA R W ⊗ G).hom = T.hom ≫ thick R I e := by
    rw [← Over.w (snd (TA R W) G), ← Category.assoc, h₁, Category.assoc, Over.w (fstG I e G)]
    exact (Category.assoc _ _ _).symm
  let ρ : (Over.map (thick R I e)).obj T ⟶ TA R W ⊗ G := Over.homMk rG hb
  let x₀ : (Over.map (thick R I e)).obj T ⟶ G := ρ ≫ fst _ _ ≫ x
  let xe : T ⟶ thickObj R I e G :=
    Over.homMk (pullback.lift x₀.left T.hom (Over.w x₀)) (pullback.lift_snd _ _ _)
  have hxl : xe.left ≫ pullback.fst G.hom (thick R I e) = x₀.left := pullback.lift_fst _ _ _
  have hxe : ρ ≫ fst _ _ ≫ x = push I e G T xe := Over.OverMorphism.ext hxl.symm
  have hy : ρ ≫ snd _ _ = push I e G T yo := Over.OverMorphism.ext h₁
  have hxe' : ρ ≫ fst _ _ ≫ (x ^ k)⁻¹ = push I e G T (xe ^ k)⁻¹ := by
    rw [map_inv, map_pow, ← hxe, ← Category.assoc, ← Category.assoc]
    exact comp_inv_pow _ x k
  have tr : ∀ (u : TA R W ⟶ G) (ue : T ⟶ thickObj R I e G), ρ ≫ fst _ _ ≫ u = push I e G T ue →
      (ue * yo).left ≫ (fstG I e G).left = rG ≫ (translPt G u).left := fun u ue hu =>
    congrArg (fun q => q.left) ((map_mul (push I e G T) ue yo).trans
      ((congrArg₂ (· * ·) hu.symm hy.symm).trans (MonObj.comp_mul ρ (fst _ _ ≫ u) (snd _ _)).symm))
  have pt : ∀ (u : TA R W ⟶ G) (ue : T ⟶ thickObj R I e G), ρ ≫ fst _ _ ≫ u = push I e G T ue →
      ue.left ≫ (fstG I e G).left = (rG ≫ (fst (TA R W) G).left) ≫ u.left := fun u ue hu =>
    (congrArg (fun q => q.left) hu.symm).trans (Category.assoc _ _ _).symm
  have h1 : ρ ≫ fst _ _ ≫ (1 : TA R W ⟶ G) = push I e G T 1 := by
    rw [map_one, MonObj.comp_one, MonObj.comp_one]
  have hq : GlobalTheory.TorusCoord.im (U.gt e) xe = 1 := by
    have : (ρ ≫ fst _ _) ≫ (1 : TA R W ⟶ D.P.A) = 1 := MonObj.comp_one _
    exact (Over.OverMorphism.ext (hx e Z (rG ≫ (fst (TA R W) G).left) xe.left (pt x xe hxe)).1).trans this
  obtain ⟨a₁, a₂⟩ := hs Z y (xe * yo).left rG rB h₁ h₂ h₃ (tr x xe hxe) z JG J hJG hJ
  obtain ⟨b₁, b₂⟩ := hs' Z y ((xe ^ k)⁻¹ * yo).left rG rB h₁ h₂ h₃ (tr _ _ hxe') z JG J hJG hJ
  refine ⟨a₁, b₁, Eq.trans ?_ (congrArg₂ (· * ·) a₂ b₂)⟩
  exact value_identity (O := Z.presheaf.stalk z) (cubV U.P.c (T := (Over.map (thick R I e)).obj T) z JG)
    (cubV D.cub (T := (Over.map (thick R I e)).obj T) z J) (push I e G T)
    (MonoidHom.mk' (fun u : T ⟶ thickObj R I e G => GlobalTheory.TorusCoord.im (U.gt e) u) (GlobalTheory.TorusCoord.im_mul (U.gt e)))
    (fun u => U.wv e u.left z JG J) (isCub_cubV D.cub (T := (Over.map (thick R I e)).obj T) hJ)
    (U.w_vals e T z JG J hJG hJ (fun u => U.wv e u.left z JG J) (fun _ => rfl)).2.2 k xe yo hq _ _ hxe hy _ _
    (hν.2 e Z (rG ≫ (fst (TA R W) G).left) xe.left (1 : T ⟶ thickObj R I e G).left (pt x xe hxe) (pt 1 1 h1)
      z JG J hJG hJ)
    (hν'.2 e Z (rG ≫ (fst (TA R W) G).left) (xe ^ k)⁻¹.left (1 : T ⟶ thickObj R I e G).left (pt _ _ hxe') (pt 1 1 h1)
      z JG J hJG hJ) _ _ _ (hτ _ ρ z JG hJG)
end GlobalTheory.UU.ProdTransl
