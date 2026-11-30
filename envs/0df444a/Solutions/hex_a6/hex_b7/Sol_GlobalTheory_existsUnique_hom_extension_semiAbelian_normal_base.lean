-- Prove2me | solution 1 for GlobalTheory.existsUnique_hom_extension_semiAbelian_normal_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:36:00.963904+00:00
-- url     : https://prove2.me/submissions/757142ae-426a-4e27-aebf-470b3d34c16d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOfIsClosedOfFiniteInterClosedPoints
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Theorems.hex_42.hex_58.Thm_GlobalTheory_HomExtension_finite_torsion_images
import Theorems.hex_f4.hex_dc.Thm_GlobalTheory_HomExtension_exists_image_point_padic
import Theorems.hex_72.hex_4d.Thm_GlobalTheory_ExtUnique_dense_open
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_ExtUnique_hom_ext_of_dominant
import Theorems.hex_bb.hex_77.Thm_GlobalTheory_ExtUnique_isMonHom_of_pullback
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_74.hex_c3.Thm_GlobalTheory_ExtUnique_pullback_map_injective
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_ExtUnique_pullback_map_left_fst
import Theorems.hex_3e.hex_53.Thm_GlobalTheory_existsUnique_extension_of_finite_specializations
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth
import Theorems.hex_5c.hex_75.Thm_GlobalTheory_isIntegral_left_of_isSemiAbelian
import Theorems.hex_bf.hex_1d.Thm_GlobalTheory_semiAbelian_torsion_finite_and_closedPoint_finiteOrder
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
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
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
open GlobalTheory
open HomExtension
namespace GlobalTheory
theorem _root_.solution : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → (∀ (K : Type) [Field K] [IsAlgClosed K] (B : Over (Sp K)) [GrpObj B], IsAbelianScheme B → ∀ n : ℕ, 1 ≤ n → Finite {x : 𝟙_ (Over (Sp K)) ⟶ B // x ^ n = 1}) → ∀ (Z : Scheme.{0}) [IsIntegral Z] (π : Z ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π] [QuasiCompact π], ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Z → ∀ (G G' P' : Over Z) [GrpObj G] [GrpObj G'] (κ : G' ⟶ P'), IsSemiAbelian G → IsSemiAbelian G' → IsProper P'.hom → IsOpenImmersion κ.left → ∀ (U : Z.Opens), (U : Set Z).Nonempty → ∀ φ : (Over.pullback U.ι).obj G ⟶ (Over.pullback U.ι).obj G', IsMonHom φ → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback U.ι).map F = φ := by
  intro hext hab Z _ π _ _ _ hZ G G' P' _ _ κ hG hG' hP hκ U hU φ hφ
  have := hG.smooth
  have := hG.quasiCompact
  have := hG'.separated
  have : IsIntegral G.left := isIntegral_left_of_isSemiAbelian G
  have hnorm : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme G.left :=
    forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth G.hom hZ
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨_, _⟩ := ExtUnique.dense_open U (U.isOpen.dense hU)
  let ν : pullback G.hom U.ι ⟶ G.left := pullback.fst G.hom U.ι
  have hκw : κ.left ≫ P'.hom = G'.hom := Over.w κ
  have hφw : φ.left ≫ pullback.snd G'.hom U.ι = pullback.snd G.hom U.ι := Over.w φ
  have hνe : ν.isoOpensRange.inv ≫ ν = ν.opensRange.ι := ν.isoOpensRange_inv_comp
  have hne : (ν.opensRange : Set G.left).Nonempty := by
    obtain ⟨z, hz⟩ := hU
    refine ⟨(η : 𝟙_ (Over Z) ⟶ G).left z, ?_⟩
    change _ ∈ Set.range (pullback.fst G.hom U.ι)
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, ← Scheme.Hom.comp_apply, Over.w]
    exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨Φ, ⟨hΦ₁, hΦ₂⟩, -⟩ := existsUnique_extension_of_finite_specializations G.left (G.hom ≫ π)
    hnorm Z P'.left G.hom P'.hom κ.left.opensRange ν.opensRange
    (ν.isoOpensRange.inv ≫ φ.left ≫ pullback.fst G'.hom U.ι ≫ κ.left) hne
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, hκw, pullback.condition,
        reassoc_of% hφw, ← pullback.condition, reassoc_of% hνe])
    (fun σ hσ => by
      obtain ⟨n, hn, hn'⟩ :=
        (semiAbelian_torsion_finite_and_closedPoint_finiteOrder hab).2 Z π G σ hσ
      refine ⟨_, (finite_torsion_images hab G' hG' (G.hom σ) hn).image κ.left, ?_, ?_⟩
      · rintro _ ⟨w, -, rfl⟩
        exact ⟨w, rfl⟩
      · rintro p _ a a₀ b rfl ha hb hb'
        obtain ⟨c, hc₁, hc₂, hc₃⟩ := exists_image_point_padic hext π U.ι hG hG' φ p a
          (a₀ ≫ ν.isoOpensRange.inv) (by rw [Category.assoc, hνe, ha]) n hn'
        have : IsSchemeTheoreticallyDominant (gPt p) :=
          ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective _ Subtype.val_injective
        have hbc : b = c ≫ κ.left := ExtUnique.hom_ext_of_dominant P'.hom
          (by rw [Category.assoc, hκw, hb', hc₁]) (gPt p)
          (by rw [hb, reassoc_of% hc₂])
        refine ⟨c (cPt p), ⟨?_, hc₃⟩, ?_⟩
        · exact (Scheme.Hom.comp_apply c G'.hom _).symm.trans
            ((congrArg (fun f => f (cPt p)) hc₁).trans (Scheme.Hom.comp_apply a G.hom _))
        · rw [hbc]
          exact (Scheme.Hom.comp_apply c κ.left _).symm)
  have hκe : κ.left.isoOpensRange.inv ≫ κ.left = κ.left.opensRange.ι :=
    κ.left.isoOpensRange_inv_comp
  let F : G ⟶ G' := Over.homMk (Φ ≫ κ.left.isoOpensRange.inv) (by
    rw [← hκw, Category.assoc, reassoc_of% hκe, hΦ₂])
  have hF : (Over.pullback U.ι).map F = φ := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · refine (ExtUnique.pullback_map_left_fst U.ι F).trans ?_
      change ν ≫ Φ ≫ κ.left.isoOpensRange.inv = _
      rw [← cancel_mono κ.left, ← cancel_epi ν.isoOpensRange.inv, Category.assoc, Category.assoc,
        hκe, reassoc_of% hνe, hΦ₁, Category.assoc]
    · exact (Over.w _).trans (Over.w _).symm
  refine ⟨F, ⟨ExtUnique.isMonHom_of_pullback U.ι F (hF ▸ hφ), hF⟩, fun F' hF' => ?_⟩
  exact ExtUnique.pullback_map_injective U.ι G G' (hF'.2.trans hF.symm)
end GlobalTheory
