-- Prove2me | solution 1 for GlobalTheory.AmpleSpreadAt.relAmple_spread_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:25:38.976617+00:00
-- url     : https://prove2.me/submissions/0e10c242-1fee-4b37-88fa-69ee169a6fa1

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenPreimageBasicOpen
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
import Theorems.hex_43.hex_ae.Thm_GlobalTheory_AmpleSpreadAt_exists_cover
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_AmpleSpread_exists_cover
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_IsAmpleLB_of_lbIso
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_IsGenerated_of_lbIso
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_isAmpleLB_of_relAmple_of_isAffine
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
namespace GlobalTheory.AmpleSpreadAt
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (q : PrimeSpectrum R) (A : Over (Sp R)) (M : LB A.left), IsProper A.hom → M.IsLB → ∀ (B : Over (Sp (Localization.AtPrime q.asIdeal))) (φ : B.left ⟶ A.left) (N : LB B.left), IsPullback φ B.hom A.hom (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) → N.IsLB → LBIso N (M.pull φ) → Out.RelAmple B N → ∃ (U : (Sp R).Opens) (_ : q ∈ U), Out.RelAmple (Over.mk (A.hom ∣_ U)) (M.pull (A.hom ⁻¹ᵁ U).ι) := by
  intro R _ _ q A M _ hM B φ N H hN hNM h
  have h₁ : IsAmpleLB (M.pull φ) :=
    (isAmpleLB_of_relAmple_of_isAffine B hN h).of_lbIso (LB.isLB_pull hM φ) hNM.symm
  obtain ⟨f, hf, n, hn, N', θ, hc, ha⟩ := exists_cover H hM h₁
  let U : (Sp R).Opens := PrimeSpectrum.basicOpen f
  refine ⟨U, hf, ?_⟩
  have hb : (Sp R).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom f) = U :=
    basicOpen_eq_of_affine (R := CommRingCat.of R) f
  have hU : IsAffineOpen U :=
    by have := (isAffineOpen_top (Sp R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom f); rwa [hb] at this
  have : IsAffine U.toScheme := hU
  have : IsProper (Over.mk (A.hom ∣_ U)).hom :=
    inferInstanceAs (IsProper (A.hom ∣_ _))
  let ψ := (A.hom ⁻¹ᵁ U).ι
  have : IsAffineHom ψ := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (isPullback_morphismRestrict A.hom U) inferInstance
  refine (relAmple_iff_isAmpleLB_of_isAffine _ (LB.isLB_pull hM _)).2
    (isAmpleLB_of_cover (LB.isLB_pull hM _) hn (fun i => secPowPull (θ i) ψ) (top_le_iff.1 fun z _ => ?_) fun i => ?_)
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc z.2)
    exact Opens.mem_iSup.2 ⟨i, (nonzeroLocus_secPowPull (θ i) ψ).ge hi⟩
  · have e : ψ ⁻¹ᵁ (Out.nonzeroLocus (θ i) ⊓ A.hom ⁻¹ᵁ PrimeSpectrum.basicOpen f) =
        Out.nonzeroLocus (secPowPull (θ i) ψ) :=
      (le_antisymm (fun z hz => hz.1) fun z hz => ⟨hz, z.2⟩).trans (nonzeroLocus_secPowPull (θ i) ψ).symm
    exact e ▸ (ha i).preimage ψ
end GlobalTheory.AmpleSpreadAt
