-- Prove2me | solution 1 for GlobalTheory.GaloisQuotient.exists_isAmpleLB_of_isAffineQuotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:05:02.819536+00:00
-- url     : https://prove2.me/submissions/7c3d7f29-d9f7-4c0e-a751-395121f7ac58

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAffineCoverOfQuotient
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverTargetOfIsGaloisCover
import Theorems.hex_44.hex_c4.Thm_GlobalTheory_GaloisQuotient_exists_sections_orbit_subset
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_25.hex_f6.Thm_GlobalTheory_QuotientNorm_exists_affine_cover_of_quotient
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.GaloisQuotient
open TopologicalSpace
namespace GlobalTheory.GaloisQuotient
theorem _root_.solution {Γ : Type} [Group Γ] [Finite Γ] {R : Type} [CommRing R]
    {X Y : Scheme.{0}} {s : X ⟶ Sp R} {ρ : Γ →* Aut X} {π : X ⟶ Y} (hq : IsAffineQuotient ρ π)
    (h : IsQProjOver s) : ∃ L : LB Y, IsAmpleLB L := by
  obtain ⟨L, n, σ, hL, haff, hcov⟩ := exists_sections_orbit_subset ρ h
  have hsep : X.IsSeparated := by
    obtain ⟨N, i, hi, hqc, he⟩ := h
    have : IsImmersion i := hi
    have hs : IsSeparated s := by
      rw [← he]
      infer_instance
    exact ⟨by rw [← terminal.comp_from s]; infer_instance⟩
  obtain ⟨L', m, σ', hL', haff', hcov'⟩ := GlobalTheory.QuotientNorm.exists_affine_cover_of_quotient Γ X Y ρ π
    ⟨hq.isAffineHom, hq.comp_eq, fun V => ⟨hq.app_injective V, fun f hf => hq.mem_range_app V f
      (fun g => ⟨hq.preimage_le V g, hf g _⟩)⟩⟩ hsep L n σ hL haff hcov
  refine ⟨L', ⟨hL', ?_, ?_⟩⟩
  · have hc : IsCompact (⋃ i, (Out.nonzeroLocus (σ' i) : Set Y)) :=
      isCompact_iUnion fun i => (haff' i).isCompact
    rw [← TopologicalSpace.Opens.coe_iSup, hcov'] at hc
    exact ⟨by simpa using hc⟩
  · intro y
    have hy : y ∈ ⨆ i, Out.nonzeroLocus (σ' i) := by rw [hcov']; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    refine ⟨1, le_rfl, GlobalTheory.secToPow (σ' i) 1, ?_, ?_⟩
    · rw [GlobalTheory.nonzeroLocus_secToPow (σ' i) le_rfl]; exact hi
    · rw [GlobalTheory.nonzeroLocus_secToPow (σ' i) le_rfl]; exact haff' i
end GlobalTheory.GaloisQuotient
