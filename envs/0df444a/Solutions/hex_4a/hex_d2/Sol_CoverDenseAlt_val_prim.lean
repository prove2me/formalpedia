-- Prove2me | solution 1 for CoverDenseAlt.val_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:35.693461+00:00
-- url     : https://prove2.me/submissions/7a417581-adae-4388-ad68-60a8f3275ca8

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_b2.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_KillsOverOfSquareZeroIdeal
import Theorems.hex_7a.hex_9d.Thm_CoverDenseAlt_val_one
import Theorems.hex_cb.hex_19.Thm_CoverDenseAlt_val_add
import Theorems.hex_54.hex_39.Thm_CoverDenseAlt_val_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open TensorProduct
open CoverDenseAlt
variable {S : Scheme.{0}} {B : Type} [CommRing B] {b : Sp B ⟶ S} {A A' : Type} [CommRing A] [CommRing A']
  {g : B →+* A} {g' : B →+* A'}
variable {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] {u : splitTorus S X ⟶ G} {Y : AddSubgroup X}
  {I : Ideal B}
namespace CoverDenseAlt
theorem _root_.solution [IsMonHom u] (hI : I ^ 2 = ⊥) (hk : KillsOver u Y (spMap (Ideal.Quotient.mk I) ≫ b))
    {U : S.Opens} (hU : IsAffineOpen U) (hb : ⊤ ≤ b ⁻¹ᵁ U) {W : G.left.Opens} (hW : IsAffineOpen W)
    (ho : ⊤ ≤ (1 : Over.mk b ⟶ G).left ⁻¹ᵁ W) (t : Over.mk (spMap g ≫ b) ⟶ splitTorus S X)
    (hY : ∀ y ∈ Y, charVal t y = 1) (i₁ i₂ Δ : A →+* A') (e₁ : i₁.comp g = g') (e₂ : i₂.comp g = g')
    (e₃ : Δ.comp g = g') (hΔ : ∀ χ, Δ (charVal t χ) = i₁ (charVal t χ) * i₂ (charVal t χ)) (s : Γ(G.left, W)) :
    Δ (val (A := A) (t ≫ u).left W (pt_in hI hk ho t hY) s) + g' (val (A := B) (1 : Over.mk b ⟶ G).left W ho s) =
      i₁ (val (A := A) (t ≫ u).left W (pt_in hI hk ho t hY) s) +
        i₂ (val (A := A) (t ≫ u).left W (pt_in hI hk ho t hY) s) := by
  have hJ : (I.map g') ^ 2 = ⊥ := sq_map hI g'
  have hb' : ⊤ ≤ (spMap g' ≫ b) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, top_le_iff.mp hb]
    simp
  have hp := pt_in hI hk ho t hY
  have h1 : ⊤ ≤ (1 : Over.mk (spMap g' ≫ b) ⟶ G).left ⁻¹ᵁ W := one_in ho g'
  have hc : ∀ (φ : A →+* A') (e : φ.comp g = g'), ∀ y ∈ Y, charVal (tm b φ e ≫ t) y = 1 := by
    intro φ e y hy
    rw [charVal_tm, hY y hy, map_one]
  have hl : ∀ (φ : A →+* A') (e : φ.comp g = g'),
      ((tm b φ e ≫ t) ≫ u).left = spMap φ ≫ (t ≫ u).left := by
    intro φ e
    simp only [tm, Over.comp_left, Over.homMk_left, Category.assoc]
  have hin : ∀ (φ : A →+* A') (e : φ.comp g = g'), ⊤ ≤ ((tm b φ e ≫ t) ≫ u).left ⁻¹ᵁ W :=
    fun φ e => pt_in hI hk ho _ (hc φ e)
  have hmul : tm b Δ e₃ ≫ t = (tm b i₁ e₁ ≫ t) * (tm b i₂ e₂ ≫ t) := by
    apply GlobalTheory.CompanionTheory.Ar.TorusModel.charVal_ext
    intro χ
    rw [GlobalTheory.CompanionTheory.Ar.TorusModel.charVal_mul, charVal_tm, charVal_tm, charVal_tm, hΔ]
  have hxy : ((tm b i₁ e₁ ≫ t) ≫ u) * ((tm b i₂ e₂ ≫ t) ≫ u) = (tm b Δ e₃ ≫ t) ≫ u := by
    rw [hmul, MonObj.mul_comp]
  have hr : ∀ (φ : A →+* A') (e : φ.comp g = g'),
      spMap (Ideal.Quotient.mk (I.map g')) ≫ ((tm b φ e ≫ t) ≫ u).left =
        spMap (Ideal.Quotient.mk (I.map g')) ≫ (1 : Over.mk (spMap g' ≫ b) ⟶ G).left :=
    fun φ e => red hk _ (hc φ e)
  have key := val_add (spMap g' ≫ b) hJ hU hb' hW h1 ((tm b i₁ e₁ ≫ t) ≫ u) ((tm b i₂ e₂ ≫ t) ≫ u)
    (hr i₁ e₁) (hr i₂ e₂) W (hin i₁ e₁) (hin i₂ e₂) (by rw [hxy]; exact hin Δ e₃) h1 s
  have hxl : (((tm b i₁ e₁ ≫ t) ≫ u) * ((tm b i₂ e₂ ≫ t) ≫ u)).left = spMap Δ ≫ (t ≫ u).left := by
    rw [hxy, hl Δ e₃]
  rw [val_comp i₁ (t ≫ u).left W hp (hl i₁ e₁) (hin i₁ e₁) s,
    val_comp i₂ (t ≫ u).left W hp (hl i₂ e₂) (hin i₂ e₂) s,
    val_comp Δ (t ≫ u).left W hp hxl _ s, val_one ho g' s] at key
  exact key
end CoverDenseAlt
