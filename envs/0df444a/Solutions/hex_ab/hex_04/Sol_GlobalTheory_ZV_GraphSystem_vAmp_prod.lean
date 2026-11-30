-- Prove2me | solution 1 for GlobalTheory.ZV.GraphSystem.vAmp_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:07:29.784284+00:00
-- url     : https://prove2.me/submissions/77011f80-a31a-4551-9dbe-6fbfa7770469

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Theorems.hex_be.hex_3f.Thm_GlobalTheory_ZV_GraphSystem_mem_subring_of_local_inverse
import Theorems.hex_f9.hex_1d.Thm_GlobalTheory_ZV_GraphSystem_nonzeroLocus_pull
import Theorems.hex_c6.hex_78.Thm_GlobalTheory_ZV_GraphSystem_nonzeroLocus_prodSec
import Theorems.hex_41.hex_f1.Thm_GlobalTheory_ZV_GraphSystem_gs_prodSec
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_AmpleSpan_isRatio_of_gs
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_a7.hex_d6.Thm_GlobalTheory_SegreCoord_gs_appLE
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_40.hex_26.Thm_GlobalTheory_ZM_RepBC_appLE_appLE
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_e6.hex_6f.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_inf
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.GraphSystem
open GlobalTheory.CechPic GlobalTheory.EndOnTorsion GlobalTheory.AmpleSpan
variable {X Y Z : Scheme.{0}}
variable {X₁ X₂ : Scheme.{0}} {M₁ : LB X₁} {M₂ : LB X₂} (a₁ : Y ⟶ X₁) (a₂ : Y ⟶ X₂)
namespace GlobalTheory.ZV.GraphSystem
theorem _root_.solution {K σ₁ σ₂ : Type} [Field K] {p₁ : X₁ ⟶ Sp K} {p₂ : X₂ ⟶ Sp K} (h₁ : M₁.IsLB) (h₂ : M₂.IsLB)
    {th₁ : σ₁ → M₁.Sec} {th₂ : σ₂ → M₂.Sec} (V₁ : VAmp p₁ M₁ th₁) (V₂ : VAmp p₂ M₂ th₂) [IsClosedImmersion a₁] :
    VAmp (a₁ ≫ p₁) (tens (M₁.pull a₁) (M₂.pull a₂)) (fun i : σ₁ × σ₂ => prodSec a₁ a₂ (th₁ i.1) (th₂ i.2)) := by
  obtain ⟨c₁, V₁⟩ := V₁
  obtain ⟨c₂, V₂⟩ := V₂
  choose f₁ r₁ q₁ g₁ using V₁
  choose f₂ r₂ q₂ g₂ using V₂
  have q₁' : ∀ i j, IsRatio (th₁ j) (th₁ i) (r₁ i j) := q₁
  have q₂' : ∀ i j, IsRatio (th₂ j) (th₂ i) (r₂ i j) := q₂
  have o₁ : ∀ i, r₁ i i = 1 := fun i => (q₁' i i).unique fun k => by rw [map_one, _root_.one_mul]
  have o₂ : ∀ i, r₂ i i = 1 := fun i => (q₂' i i).unique fun k => by rw [map_one, _root_.one_mul]
  have m₁ : ∀ x, ∃ i, x ∈ Out.nonzeroLocus (th₁ i) := fun x =>
    TopologicalSpace.Opens.mem_iSup.1 (by rw [c₁]; trivial)
  have m₂ : ∀ x, ∃ i, x ∈ Out.nonzeroLocus (th₂ i) := fun x =>
    TopologicalSpace.Opens.mem_iSup.1 (by rw [c₂]; trivial)
  refine ⟨top_le_iff.1 fun y _ => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := m₁ (a₁ y)
    obtain ⟨i', hi'⟩ := m₂ (a₂ y)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨(i, i'), (nonzeroLocus_prodSec a₁ a₂ _ _).ge ⟨hi, hi'⟩⟩
  rintro ⟨i, i'⟩
  have eV := nonzeroLocus_prodSec a₁ a₂ (th₁ i) (th₂ i')
  have hW : IsAffineOpen (a₁ ⁻¹ᵁ Out.nonzeroLocus (th₁ i)) := (f₁ i).preimage a₁
  have hV : IsAffineOpen (Out.nonzeroLocus (prodSec a₁ a₂ (th₁ i) (th₂ i'))) := by
    rw [eV, inf_comm, ← nonzeroLocus_pull M₂]
    exact isAffineOpen_nonzeroLocus_inf (pull_isLB h₂ a₂) _ hW
  have l₁ := eV.le.trans inf_le_left
  have l₂ := eV.le.trans inf_le_right
  let r : σ₁ × σ₂ → Γ(Y, Out.nonzeroLocus (prodSec a₁ a₂ (th₁ i) (th₂ i'))) := fun j =>
    (a₁.appLE _ _ l₁).hom (r₁ i j.1) * (a₂.appLE _ _ l₂).hom (r₂ i' j.2)
  refine ⟨hV, r, fun j => isRatio_of_gs (s := prodSec a₁ a₂ (th₁ j.1) (th₂ j.2)) fun y hy => ?_, fun f => ?_⟩
  · obtain ⟨k, hk⟩ := exists_chart h₁ (a₁ y)
    obtain ⟨k', hk'⟩ := exists_chart h₂ (a₂ y)
    refine ⟨(fun _ => k, fun _ => k'), ⟨mem_pull.2 hk, mem_pull.2 hk'⟩, ?_⟩
    rw [gs_prodSec a₁ a₂ _ _ y hk hk', gs_prodSec a₁ a₂ _ _ y hk hk', gs_mul _ y _ hy,
      SegreCoord.gs_appLE a₁ y _ hy, SegreCoord.gs_appLE a₂ y _ hy, (q₁' i j.1).gs a₁ y (l₁ hy) hk,
      (q₂' i' j.2).gs a₂ y (l₂ hy) hk']
    ring
  let c : K →+* Γ(Y, Out.nonzeroLocus (prodSec a₁ a₂ (th₁ i) (th₂ i'))) :=
    RingHom.comp ((a₁ ≫ p₁).appLE ⊤ _ le_top).hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  let S := (MvPolynomial.eval₂Hom c r).range
  have hr : ∀ j, r j ∈ S := fun j => ⟨MvPolynomial.X j, MvPolynomial.eval₂Hom_X' _ _ _⟩
  refine Exists.imp (fun F hF => Eq.symm hF)
    (RingHom.mem_range.1 (mem_subring_of_local_inverse hW hV l₁ S (fun a => ?_) (fun y _ => ?_) f))
  · obtain ⟨a, rfl⟩ := a₁.app_surjective _ (f₁ i) a
    obtain ⟨F, rfl⟩ := g₁ i a
    change (a₁.appLE _ _ l₁).hom _ ∈ S
    rw [MvPolynomial.eval₂_comp_left]
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) fun j => ?_
    · exact ⟨MvPolynomial.C (MvPolynomial.coeff d F), (MvPolynomial.eval₂Hom_C _ _ _).trans
        (RepBC.appLE_appLE a₁ p₁ (U := ⊤) le_top l₁ le_top
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (MvPolynomial.coeff d F))).symm⟩
    · have := hr (j, i')
      simpa only [r, o₂, map_one, _root_.mul_one, Function.comp_apply] using this
  · obtain ⟨k, hk⟩ := m₂ (a₂ y)
    refine ⟨a₂ ⁻¹ᵁ Out.nonzeroLocus (th₂ k), (a₂.appLE _ _ le_rfl).hom (r₂ k i'), (a₂.appLE _ _ l₂).hom (r₂ i' k),
      hk, ?_, fun z hz hz' => eV.ge ⟨hz, ?_⟩, fun z hz hz' => ?_⟩
    · have := hr (i, k)
      simpa only [r, o₁, map_one, _root_.one_mul] using this
    · have hzk := Y.basicOpen_le _ hz'
      have e := (isUnit_gs_iff (𝟙 Y) z _ hzk _).2 hz'
      rw [SegreCoord.gs_appLE a₂ z _ hzk, isUnit_gs_iff a₂ z _ hzk, (q₂' k i').basicOpen] at e
      exact e.2
    · obtain ⟨l, hl⟩ := exists_chart h₂ (a₂ z)
      rw [SegreCoord.gs_appLE a₂ z _ hz, SegreCoord.gs_appLE a₂ z _ hz']
      refine ((mem_nonzeroLocus_iff_gs (th₂ k) a₂ z hl).1 hz').mul_right_cancel ?_
      rw [_root_.mul_assoc, ← (q₂' k i').gs a₂ z hz' hl, ← (q₂' i' k).gs a₂ z (l₂ hz) hl, _root_.one_mul]
end GlobalTheory.ZV.GraphSystem
