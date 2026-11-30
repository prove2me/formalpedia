-- Prove2me | solution 1 for GlobalTheory.GaloisQuotient.exists_sections_orbit_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:40:51.933576+00:00
-- url     : https://prove2.me/submissions/636934d9-2b2b-44c9-b68c-51750e84ba44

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
import Theorems.hex_49.hex_16.Thm_GlobalTheory_GaloisQuotient_exists_sec_nonzeroLocus_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_Cartier_IsRegularSec_secPow
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_c8.hex_af.Thm_GlobalTheory_nonzeroLocus_secCast
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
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
theorem _root_.solution {Γ : Type} [Group Γ] [Finite Γ] {R : Type} [CommRing R] {X : Scheme.{0}}
    {s : X ⟶ Sp R} (ρ : Γ →* Aut X) (h : IsQProjOver s) :
    ∃ (L : LB X) (n : ℕ) (σ : Fin n → LB.Sec L), L.IsLB ∧ (∀ i, IsAffineOpen (Out.nonzeroLocus (σ i))) ∧
      ∀ x : X, ∃ i, ∀ g, (ρ g).hom x ∈ Out.nonzeroLocus (σ i) := by
  classical
  obtain ⟨N, i, hi, hqc, he⟩ := h
  have : IsImmersion i := hi
  have : QuasiCompact i := hqc
  have hPc : CompactSpace (PSpace R N) := by
    have hc : IsCompact (⋃ k, (ProjSpace.chart R N k : Set (PSpace R N))) :=
      isCompact_iUnion fun k => (ProjSpace.isAffineOpen_chart R N k).isCompact
    rw [← TopologicalSpace.Opens.coe_iSup, ProjSpace.iSup_chart] at hc
    exact ⟨by simpa using hc⟩
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace i
  have hmem : ∀ x, i x ∈ i.coborderRange := fun x => by
    exact subset_coborder (Set.mem_range_self x)
  have haffpre : ∀ D : (PSpace R N).Opens, D ≤ i.coborderRange → IsAffineOpen D →
      IsAffineOpen (i ⁻¹ᵁ D) := by
    intro D hD hA
    have h1 : IsAffineOpen (i.coborderRange.ι ⁻¹ᵁ D) :=
      hA.preimage_of_isOpenImmersion _ (by rwa [Scheme.Opens.opensRange_ι])
    have h2 := h1.preimage i.liftCoborder
    rwa [← Scheme.Hom.comp_preimage, i.liftCoborder_ι] at h2
  have key : ∀ x : X, ∃ n, 1 ≤ n ∧ ∃ t : (lbPow (ProjSpace.O1 R N) n).Sec,
      Set.range (fun g => i ((ρ g).hom x)) ⊆ Out.nonzeroLocus t ∧
        Out.nonzeroLocus t ≤ i.coborderRange ∧ IsAffineOpen (Out.nonzeroLocus t) :=
    fun x => exists_sec_nonzeroLocus_le (Set.finite_range _) _ (by rintro _ ⟨g, rfl⟩; exact hmem _)
  choose n hn t hts htU hta using key
  let W : X → Set X := fun x => {y | ∀ g, i ((ρ g).hom y) ∈ Out.nonzeroLocus (t x)}
  have hWo : ∀ x, IsOpen (W x) := fun x => by
    have hW : W x = ⋂ g, ((ρ g).hom ≫ i) ⁻¹' (Out.nonzeroLocus (t x) : Set (PSpace R N)) := by
      ext y
      simp [W]
    rw [hW]
    exact isOpen_iInter_of_finite fun g =>
      (Out.nonzeroLocus (t x)).isOpen.preimage ((ρ g).hom ≫ i).continuous
  have hWx : ∀ x, x ∈ W x := fun x g => hts x ⟨g, rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun y _ => Set.mem_iUnion.2 ⟨y, hWx y⟩)
  let M := ∏ x ∈ F, n x
  have hdvd : ∀ x ∈ F, n x ∣ M := fun x hx => Finset.dvd_prod_of_mem n hx
  have hMpos : 0 < M := Finset.prod_pos fun x _ => hn x
  let e := F.equivFin
  let sec : F → (lbPow (ProjSpace.O1 R N) M).Sec := fun x =>
    GlobalTheory.secCast (Nat.mul_div_cancel' (hdvd x x.2)) (GlobalTheory.secPow (t x) (M / n x))
  have hloc : ∀ x : F, Out.nonzeroLocus (GlobalTheory.secPull (sec x) i) = i ⁻¹ᵁ Out.nonzeroLocus (t x) :=
    fun x => by
      rw [GlobalTheory.nonzeroLocus_secPull, GlobalTheory.nonzeroLocus_secCast, GlobalTheory.nonzeroLocus_secPow]
      exact Nat.div_pos (Nat.le_of_dvd hMpos (hdvd x x.2)) (hn x)
  refine ⟨(lbPow (ProjSpace.O1 R N) M).pull i, F.card, fun k => GlobalTheory.secPull (sec (e.symm k)) i,
    pull_isLB (GlobalTheory.isLB_lbPow (GlobalTheory.ProjSpace.O1_isLB R N) M) i, fun k => ?_, fun y => ?_⟩
  · rw [hloc]
    exact haffpre _ (htU _) (hta _)
  · obtain ⟨x, hxF, hy⟩ : ∃ x ∈ F, y ∈ W x := by simpa using hF (Set.mem_univ y)
    refine ⟨e ⟨x, hxF⟩, fun g => ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [hloc]
    exact hy g
end GlobalTheory.GaloisQuotient
