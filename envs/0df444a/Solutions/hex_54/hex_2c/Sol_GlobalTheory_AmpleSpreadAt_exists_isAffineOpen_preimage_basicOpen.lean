-- Prove2me | solution 1 for GlobalTheory.AmpleSpreadAt.exists_isAffineOpen_preimage_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:57:23.371677+00:00
-- url     : https://prove2.me/submissions/0dc4cb62-1b3e-4ed4-bcfe-1b60ec739545

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenPreimageBasicOpen
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
import Theorems.hex_79.hex_21.Thm_GlobalTheory_AmpleSpreadAt_spMap_eq_fromSpecStalk
import Theorems.hex_dc.hex_d6.Thm_GlobalTheory_AmpleSpreadAt_exists_isAffineOpen_preimage_basicOpen_of_stalk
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
open GlobalTheory GlobalTheory.AmpleSpreadAt
open GlobalTheory.SecSpread GlobalTheory.LBGerm
variable {R : Type} [CommRing R] {q : PrimeSpectrum R}
  {X X' : Scheme.{0}} {p : X ⟶ Sp R} {φ : X' ⟶ X} {π : X' ⟶ Sp (Localization.AtPrime q.asIdeal)}
namespace GlobalTheory.AmpleSpreadAt
theorem _root_.solution
    (H : IsPullback φ π p (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))) [QuasiCompact p]
    [QuasiSeparated p] [IsAffine X'] : ∃ f : R, f ∉ q.asIdeal ∧ IsAffineOpen (p ⁻¹ᵁ PrimeSpectrum.basicOpen f) := by
  have h₀ : IsPullback (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))
      (Spec.map (Spec.stalkIso (CommRingCat.of R) (q : Sp R)).hom) (𝟙 _) ((Sp R).fromSpecStalk (q : Sp R)) :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (spMap_eq_fromSpecStalk q).symm⟩
  have H' := H.paste_vert h₀
  rw [Category.comp_id] at H'
  obtain ⟨f, hf, h⟩ := exists_isAffineOpen_preimage_basicOpen_of_stalk H'
  exact ⟨f, hf, h⟩
end GlobalTheory.AmpleSpreadAt
