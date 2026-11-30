-- Prove2me | solution 1 for GlobalTheory.ZJ.Core.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:28.41106+00:00
-- url     : https://prove2.me/submissions/c8f1b93a-d267-44fb-8b6f-283713fa3d14

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_1f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalCoordinates
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_a8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoordReducedFibreClosedPoint
import Theorems.hex_64.hex_c6.Thm_GlobalTheory_ZJ_FibreCoord_exists_coords_ring
import Theorems.hex_8b.hex_25.Thm_GlobalTheory_ZJ_FibreCoord_exists_chart_ring
import Theorems.hex_88.hex_94.Thm_GlobalTheory_ZJ_FibreCoord_maximalIdeal_stalk_eq
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_07.hex_a0.Thm_GlobalTheory_ZJ_core_basic
import Theorems.hex_a0.hex_6e.Thm_GlobalTheory_ZJ_kb_isAlgClosed_and_conj
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_jacobson_closedPoints_tools_int
import Theorems.hex_ff.hex_31.Thm_GlobalTheory_padicAlgCl_integral_points
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory.ZJ
open FibreCoord
namespace GlobalTheory.ZJ
namespace Core
theorem _root_.solution : ∀ C : Core, C.HasTests → C.Fib → ∀ w : C.G.toScheme, IsClosed ({w} : Set C.G.toScheme) → ∃ (W : C.G.toScheme.Opens) (hw : w ∈ W) (u : Fin C.g → Γ(C.G.toScheme, W)), IsAffineOpen W ∧ C.Coord w W hw u := by
  intro C hT hF w hwc
  obtain ⟨-, hlft, -, hint, hflat, -, -, -, -, -, -, hdom, -⟩ := GlobalTheory.ZJ.core_basic C
  haveI := C.lft
  obtain ⟨p, _, b, hb, hbU⟩ := padicAlgCl_integral_points.1 C.G.toScheme (C.GG.hom ≫ C.π) w hwc
    (C.GG.hom ⁻¹ᵁ C.U) (by
      obtain ⟨z, hz, x, rfl⟩ := C.GG.hom.denseRange.inter_open_nonempty _ C.U.isOpen C.ne
      exact ⟨x, hz⟩)
  haveI := (GlobalTheory.ZJ.kb_isAlgClosed_and_conj p).1
  obtain ⟨τ⟩ := hT p (b ≫ C.GG.hom) (by
    rintro _ ⟨t, rfl⟩
    have := hbU ⟨t, rfl⟩
    rw [← Category.assoc, Scheme.Hom.comp_apply]
    exact this)
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (X := C.Z) (x := C.GG.hom w) (U := ⊤) trivial
  obtain ⟨W, hW, hw, hle⟩ := exists_isAffineOpen_mem_and_subset (X := C.G.toScheme) (x := w)
    (U := C.GG.hom ⁻¹ᵁ V) hzV
  have hle' : W ≤ C.GG.hom ⁻¹ᵁ V := hle
  have hxw : ∀ t, (rPt p ≫ b) t = w := fun t => by
    rw [Scheme.Hom.comp_apply, ← hb]
    congr 1
    rw [Subsingleton.elim t (IsLocalRing.closedPoint (kb p))]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue (OO p))
  have hr : Set.range (rPt p ≫ b) ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    rw [hxw]
    exact hw
  let ψ : Γ(C.G.toScheme, W) →+* kb p := (Spec.preimage (IsOpenImmersion.lift hW.fromSpec (rPt p ≫ b) hr)).hom
  have hψ : spMap ψ ≫ hW.fromSpec = rPt p ≫ b := by
    have h1 : spMap ψ = IsOpenImmersion.lift hW.fromSpec (rPt p ≫ b) hr := Spec.map_preimage _
    rw [h1, IsOpenImmersion.lift_fac]
  have hm : RingHom.ker ψ = (hW.primeIdealOf ⟨w, hw⟩).asIdeal := by
    have h1 : spMap ψ (IsLocalRing.closedPoint (kb p)) = hW.primeIdealOf ⟨w, hw⟩ := by
      apply hW.fromSpec.isOpenEmbedding.injective
      rw [hW.fromSpec_primeIdealOf]
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [hψ]
      exact hxw _
    rw [← h1, RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot]
    rfl
  let α : Γ(C.Z, V) →+* Γ(C.G.toScheme, W) := (C.GG.hom.appLE V W hle').hom
  have hsq : hW.fromSpec ≫ C.GG.hom = spMap α ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec C.GG.hom hV hW hle').symm
  let h : pullback τ.H.hom (rPt p ≫ spMap τ.j) ⟶ pullback C.GG.hom (rPt p ≫ b ≫ C.GG.hom) :=
    pullback.lift (pullback.fst _ _ ≫ τ.f) (pullback.snd _ _) (by
      rw [Category.assoc, τ.f_over, pullback.condition_assoc, Category.assoc, τ.fac])
  have h1 : h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ τ.f := pullback.lift_fst _ _ _
  have h2 : h ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  haveI := τ.imm h h1 h2
  haveI : SmoothOfRelativeDimension C.g (h ≫ pullback.snd _ _) := by
    rw [h2]
    exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := C.g)).of_isPullback
      (IsPullback.of_hasPullback _ _) τ.smooth
  obtain ⟨B, _, _, β, hB, hβ, hgen, hpt⟩ := exists_chart_ring (g := C.g) C.GG.hom α (ψ.comp α) hW.fromSpec
    hV.fromSpec hsq (rPt p ≫ b ≫ C.GG.hom) (by
      rw [← Category.assoc, ← hψ, Category.assoc, hsq, ← Category.assoc, ← Spec.map_comp]
      rfl) h (fun x hx => by
      obtain ⟨c, hc, hc'⟩ := hF p _ τ (x ≫ pullback.fst _ _) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hx, Category.id_comp])
      refine ⟨pullback.lift c (𝟙 _) (by rw [hc, Category.id_comp]), ?_⟩
      apply pullback.hom_ext
      · rw [Category.assoc, h1, pullback.lift_fst_assoc, hc']
      · rw [Category.assoc, h2, pullback.lift_snd, hx])
  haveI : Finite (Γ(C.G.toScheme, W) ⧸ RingHom.ker ψ) := by
    haveI := (jacobson_closedPoints_tools_int _ (C.GG.hom ≫ C.π)).2.1 w hwc
    letI := C.G.toScheme.presheaf.algebra_section_stalk (⟨w, hw⟩ : W)
    haveI := hW.isLocalization_stalk ⟨w, hw⟩
    haveI : Finite (C.G.toScheme.presheaf.stalk w ⧸ IsLocalRing.maximalIdeal (C.G.toScheme.presheaf.stalk w)) :=
      ‹Finite (C.G.toScheme.residueField w)›
    rw [hm, ← IsLocalization.AtPrime.comap_maximalIdeal (C.G.toScheme.presheaf.stalk w)
      (hW.primeIdealOf ⟨w, hw⟩).asIdeal]
    exact Finite.of_injective _ Ideal.quotientMap_injective
  obtain ⟨u, s, hs, hu, H⟩ := exists_coords_ring α
    (HasRingHomProperty.appLE @LocallyOfFiniteType C.GG.hom hlft ⟨V, hV⟩ ⟨W, hW⟩ hle') ψ hB β hβ hgen hpt
  exact ⟨W, hw, u, hW, maximalIdeal_stalk_eq C.GG.hom hW hle' w hw u s _ hm hs hu H⟩
end Core
end GlobalTheory.ZJ
