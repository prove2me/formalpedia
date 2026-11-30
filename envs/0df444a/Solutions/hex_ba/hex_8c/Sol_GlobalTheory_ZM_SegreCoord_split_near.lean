-- Prove2me | solution 1 for GlobalTheory.ZM.SegreCoord.split_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:49:45.714083+00:00
-- url     : https://prove2.me/submissions/b4e74e34-ded5-4ea1-925d-154e186b86e6

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Theorems.hex_61.hex_91.Thm_GlobalTheory_ZM_SegreCoord_secCoord_box
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_ZM_SegreCoord_spc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_ZM_SegreCoord_uniq
import Theorems.hex_d1.hex_e8.Thm_GlobalTheory_AbLaw_Segre_isLB_box
import Theorems.hex_66.hex_b5.Thm_GlobalTheory_T_sectionCoordinateVector_exists_locally
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SegreCoord
open GlobalTheory.ZM.RepBC GlobalTheory.AbLaw.Segre
variable {X Y P : Scheme.{0}} (p : P ⟶ X) (q : P ⟶ Y) {H : LB X} {K : LB Y} {σ₁ σ₂ : Type}
  (s : σ₁ → H.Sec) (t : σ₂ → K.Sec)
namespace GlobalTheory.ZM.SegreCoord
theorem _root_.solution (hH : H.IsLB) (hK : K.IsLB) {T : Type} [CommRing T] (x : Sp T ⟶ P)
    (w : σ₁ × σ₂ → T) (hw : SecCoord (box p q H K) (fun i : σ₁ × σ₂ => boxSec p q (s i.1) (t i.2)) x w)
    (z : Sp T) : ∃ (T' : Type) (_ : CommRing T') (φ : T →+* T'), IsOpenImmersion (spMap φ) ∧
      z ∈ Set.range (spMap φ) ∧ ∃ a b, SecCoord H s (spMap φ ≫ x ≫ p) a ∧ SecCoord K t (spMap φ ≫ x ≫ q) b ∧
        ∀ i, φ (w i) = a i.1 * b i.2 := by
  obtain ⟨f, hf, a, ha⟩ := (GlobalTheory.T.sectionCoordinateVector_exists_locally X H σ₁ s hH).2.1 T (x ≫ p) z
  obtain ⟨z', hz'⟩ : z ∈ Set.range (spMap (algebraMap T (Localization.Away f))) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf
  obtain ⟨g, hg, b, hb⟩ := (GlobalTheory.T.sectionCoordinateVector_exists_locally Y K σ₂ t hK).2.1 _
    (spMap (algebraMap T (Localization.Away f)) ≫ x ≫ q) z'
  obtain ⟨z'', hz''⟩ : z' ∈ Set.range (spMap (algebraMap _ (Localization.Away g))) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).ge hg
  have ha' := bc hH ha (algebraMap _ (Localization.Away g))
  rw [← Category.assoc, spc] at ha' hb
  set φ := (algebraMap _ (Localization.Away g)).comp (algebraMap T (Localization.Away f)) with hφ
  obtain ⟨u, hu⟩ := uniq (isLB_box p q hH hK)
    (secCoord_box p q s t (spMap φ ≫ x) _ b (by rw [Category.assoc]; exact ha') (by rw [Category.assoc]; exact hb))
    (bc (isLB_box p q hH hK) hw φ)
  refine ⟨_, inferInstance, φ, ?_, ⟨z'', ?_⟩, _, b, scale hH ha' u, hb,
    fun i => (hu i).trans (_root_.mul_assoc _ _ _).symm⟩
  · rw [hφ, ← spc]; infer_instance
  · rw [hφ, ← spc, Scheme.Hom.comp_apply, hz'', hz']
end GlobalTheory.ZM.SegreCoord
