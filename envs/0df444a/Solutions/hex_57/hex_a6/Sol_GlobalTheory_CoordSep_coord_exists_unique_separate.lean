-- Prove2me | solution 1 for GlobalTheory.CoordSep.coord_exists_unique_separate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:49.918426+00:00
-- url     : https://prove2.me/submissions/81539abd-fffa-4b2d-b3c5-0ad5f669ea4a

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
import Theorems.hex_6b.hex_4b.Thm_GlobalTheory_CoordSep_value_smul
import Theorems.hex_fa.hex_c2.Thm_GlobalTheory_CoordSep_exists_rescale
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_CoordSep_exists_frame
import Theorems.hex_82.hex_96.Thm_GlobalTheory_CoordSep_isCoordPt_iff
import Theorems.hex_35.hex_28.Thm_GlobalTheory_CoordSep_IsThetaFam_exists_unit
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_CoordSep_isThetaPt_iff
import Theorems.hex_38.hex_e2.Thm_GlobalTheory_CoordSep_isCoordPt_iff_unit
import Theorems.hex_cb.hex_98.Thm_GlobalTheory_CoordSep_exists_isThetaFam
import Theorems.hex_69.hex_2c.Thm_GlobalTheory_CoordSep_eq_and_ne_zero
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_70.hex_89.Thm_GlobalTheory_SepPoints_exists_isValueAt
import Theorems.hex_06.hex_83.Thm_GlobalTheory_ThetaPtExist_exists_isValueAt
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
theorem _root_.solution : Laws → ∀ (K : Type) [Field K] [IsAlgClosed K] (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (s : Sp K ⟶ S) (m : ℕ), Odd m → (m : K) ≠ 0 → ∀ (Ix : Type) (x : Ix → (Over.mk s ⟶ P.A)), (∀ i, x i ^ m ^ 2 = 1) → (∀ z, ∃ v : Ix → K, IsCoordPt P m x z fun i => fnOf (v i)) ∧ (∀ z (v v' : Ix → K), (IsCoordPt P m x z fun i => fnOf (v i)) → ((IsCoordPt P m x z fun i => fnOf (v' i)) ↔ ∃ c : Kˣ, v' = (c : K) • v)) ∧ (∀ v : Ix → K, (IsThetaPt P m x fun i => fnOf (v i)) ↔ IsCoordPt P m x 1 fun i => fnOf (v i)) ∧ (3 ≤ m → (∀ y : Over.mk s ⟶ P.A, y ^ m ^ 2 = 1 → ∃ i, x i = y) → ∀ z z' (v : Ix → K), (IsCoordPt P m x z fun i => fnOf (v i)) → (IsCoordPt P m x z' fun i => fnOf (v i)) → z = z' ∧ v ≠ 0) := by
  intro hLaw K _ _ S _ P s m hm hK Ix x hx
  let e : Γ((Over.mk s).left, ⊤) ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  have he : ∀ a : K, fnOf a = e.symm a := fun _ => rfl
  haveI : Subsingleton (Over.mk s).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  haveI : Nonempty (Over.mk s).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have hu : IsUnit (m : Γ((Over.mk s).left, ⊤)) := by
    rw [← map_natCast e.symm]
    exact (IsUnit.mk0 _ hK).map e.symm
  refine ⟨fun z => ?_, fun z v v' H => ?_, fun v => isThetaPt_iff hm hu x _, fun h3 hall z z' v H H' => ?_⟩
  · obtain ⟨t, ht⟩ := exists_isThetaFam hLaw s hm x hx
    obtain ⟨τ, hτ⟩ := exists_frame (k := (m : ℤ) ^ 2) P.isLB z
    choose w hw using fun i => ThetaPtExist.exists_isValueAt P.isLB (t i) z τ hτ
    refine ⟨fun i => e (w i), (isCoordPt_iff P hm hu x z _).2 ⟨t, τ, ht, hτ, fun i => ?_⟩⟩
    rw [he, e.symm_apply_apply]
    exact hw i
  · refine (isCoordPt_iff_unit hLaw.globalFns H _).trans ⟨fun ⟨u, h⟩ => ⟨Units.map e.toMonoidHom u, funext fun i => ?_⟩,
      fun ⟨c, h⟩ => ⟨Units.map e.symm.toMonoidHom c, fun i => ?_⟩⟩
    · have q := (congrArg e (h i)).trans (map_mul e _ _)
      exact (e.apply_symm_apply (v' i)).symm.trans (q.trans (congrArg (_ * ·) (e.apply_symm_apply (v i))))
    · subst h
      exact map_mul e.symm (c : K) (v i)
  · obtain ⟨t, τ, ht, hτ, hv⟩ := (isCoordPt_iff P hm hu x z _).1 H
    obtain ⟨t', τ', ht', hτ', hv'⟩ := (isCoordPt_iff P hm hu x z' _).1 H'
    obtain ⟨u, hu'⟩ := ht'.exists_unit hLaw.globalFns hm ht
    obtain ⟨τ'', hτ'', h⟩ := exists_rescale hτ' u⁻¹
    obtain ⟨h₁, h₂⟩ := eq_and_ne_zero hLaw s h3 hK (Nat.cast_pow m 2).symm hall ht hτ hτ'' hv fun i => by
      have := h _ _ (value_smul P.isLB (hu' i) hτ' (hv' i))
      rwa [Units.inv_mul_cancel_left] at this
    exact ⟨h₁, fun h0 => h₂ fun i => by rw [h0]; exact map_zero e.symm⟩
end GlobalTheory.CoordSep
