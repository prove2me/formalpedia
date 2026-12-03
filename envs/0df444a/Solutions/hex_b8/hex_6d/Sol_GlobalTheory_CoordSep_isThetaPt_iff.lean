-- Prove2me | solution 1 for GlobalTheory.CoordSep.isThetaPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:07:00.403842+00:00
-- url     : https://prove2.me/submissions/5bc7abcb-f20c-478c-8eda-e6d2f42c5ee3

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Theorems.hex_fa.hex_c2.Thm_GlobalTheory_CoordSep_exists_rescale
import Theorems.hex_82.hex_96.Thm_GlobalTheory_CoordSep_isCoordPt_iff
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d4.hex_0d.Thm_GlobalTheory_ThetaCoord_isThetaPtOver_of_subsingleton
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_ThetaCoord_isThetaPtOver_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.CoordSep
open GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} (P : PolAV S) {T : Over S}
variable {P}
namespace GlobalTheory.CoordSep
theorem _root_.solution [Subsingleton T.left] [Nonempty T.left] {k : ℕ} (hk : Odd k) (hu : IsUnit (k : Γ(T.left, ⊤)))
    {I : Type} (x : I → (T ⟶ P.A)) (v : I → Γ(T.left, ⊤)) : IsThetaPt P k x v ↔ IsCoordPt P k x 1 v := by
  rw [isCoordPt_iff P hk hu]
  constructor
  · intro H
    obtain ⟨th, s1, α, τ, U, t, w, u, h1, h2, h3, h4, h5, h6, h7, h8⟩ := isThetaPtOver_of_subsingleton P H
    obtain ⟨τ', hτ', h⟩ := exists_rescale h3 u
    exact ⟨t, τ', ⟨th, s1, α, U, h1, h2, h4, h5, h6⟩, hτ', fun i => h8 i ▸ h _ _ (h7 i)⟩
  · rintro ⟨t, τ, ⟨th, s1, α, U, h1, h2, h4, h5, h6⟩, h3, h7⟩
    refine ⟨hk, hu, fun p => ⟨⊤, trivial, ?_⟩⟩
    obtain ⟨h, hh⟩ := exists_section (T := T) (V := ⊤) (p := p) trivial
    have hi : overResι (T := T) ⊤ ≫ h = 𝟙 _ := by
      haveI : Mono (overResι (T := T) ⊤) :=
        Over.mono_of_mono_left _ (hk := inferInstanceAs (Mono (⊤ : T.left.Opens).ι))
      rw [← cancel_mono (overResι (T := T) ⊤), Category.assoc, hh, Category.comp_id, Category.id_comp]
    exact isThetaPtOver_pull P ⟨th, s1, α, τ, U, t, v, 1, h1, h2, h3, h4, h5, h6, h7,
      fun i => (_root_.one_mul _).symm⟩ (overResι ⊤) h hi
end GlobalTheory.CoordSep
