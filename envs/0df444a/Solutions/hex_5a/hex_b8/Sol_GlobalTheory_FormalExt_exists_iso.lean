-- Prove2me | solution 1 for GlobalTheory.FormalExt.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:05:58.834921+00:00
-- url     : https://prove2.me/submissions/72b8f0e5-5777-417b-ae65-9ff581d18353

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_24.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralAndIsNormalSchemeOfSmoothDvr
import Definitions.hex_cf.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenImmersionSpMapOfIsDiscreteValuationRing
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_2f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoExtendsSemiAbelianDvrInducingFormal
import Theorems.hex_9c.hex_2d.Thm_GlobalTheory_FormalExt_hom_ext_of_flat_family
import Theorems.hex_3f.hex_af.Thm_GlobalTheory_FormalExt_eq_of_isIso_pullback
import Theorems.hex_4f.hex_67.Thm_GlobalTheory_FormalExt_range_thick
import Theorems.hex_de.hex_50.Thm_GlobalTheory_FormalExt_map_eq_iff
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_FormalExt_isMonHom_of_thick
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_0b.hex_32.Thm_GlobalTheory_GenericExt_eq_closedPoint_of_not_mem_range
import Theorems.hex_da.hex_38.Thm_GlobalTheory_GenericExt_isOpenImmersion_jK
import Theorems.hex_89.hex_ef.Thm_GlobalTheory_GenericExt_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_6b.hex_c4.Thm_GlobalTheory_isIntegral_and_isNormalScheme_of_smooth_dvr
import Theorems.hex_a1.hex_7e.Thm_GlobalTheory_isIso_of_quasiFinite_of_isIso_genericFibre_dvr
import Theorems.hex_7b.hex_33.Thm_GlobalTheory_over_ext_of_schemeTheoreticallyDominant
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ee.hex_c2.Thm_GlobalTheory_schemeTheoreticallyDominant_fractionField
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalExt
variable {R : Type} [CommRing R] (I : Ideal R)
namespace GlobalTheory.FormalExt
theorem _root_.solution [IsDomain R] [IsDiscreteValuationRing R] (hI : I = IsLocalRing.maximalIdeal R)
    {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [GrpObj G'] (hG : IsSemiAbelian G) (hG' : IsSemiAbelian G')
    (j : ∀ e : ℕ, thickObj R I e G' ≅ thickObj R I e G) (hj : ∀ e, IsMonHom (j e).hom)
    (ΦK : (Over.pullback (jK R)).obj G' ≅ (Over.pullback (jK R)).obj G)
    (H : ∀ x : (thickObj R I 0 G').left, ∃ (T : Scheme.{0}) (g' : T ⟶ G'.left) (g : T ⟶ G.left), Flat g' ∧
      (fstG I 0 G').left x ∈ Set.range g' ∧ g ≫ G.hom = g' ≫ G'.hom ∧
      (∀ (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ ((Over.pullback (jK R)).obj G').left),
        r ≫ pullback.fst G'.hom (jK R) = ρ ≫ g' → r ≫ ΦK.hom.left ≫ pullback.fst G.hom (jK R) = ρ ≫ g) ∧
      ∀ (e : ℕ) (Z : Scheme.{0}) (ρ : Z ⟶ T) (r : Z ⟶ (thickObj R I e G').left),
        r ≫ (fstG I e G').left = ρ ≫ g' → r ≫ (j e).hom.left ≫ (fstG I e G).left = ρ ≫ g) :
    ∃ ψ : G' ≅ G, IsMonHom ψ.hom ∧ (Over.pullback (jK R)).map ψ.hom = ΦK.hom ∧
      ∀ e : ℕ, (fstG I e G').left ≫ ψ.hom.left = (j e).hom.left ≫ (fstG I e G).left := by
  have := hG.smooth
  have := hG.separated
  have := hG.quasiCompact
  have := hG.geomConnected
  have := hG'.smooth
  have := hG'.separated
  have := hG'.quasiCompact
  have := hG'.geomConnected
  have := GlobalTheory.GenericExt.isOpenImmersion_jK R
  have := GlobalTheory.schemeTheoreticallyDominant_fractionField R (FractionRing R)
  have hint : IsIntegral G'.left :=
    (GlobalTheory.isIntegral_and_isNormalScheme_of_smooth_dvr R (FractionRing R) G' inferInstance
      (inferInstanceAs (ConnectedSpace ↥(pullback G'.hom (jK R))))).1
  have hx0 : ∀ x : G'.left, I ≤ (G'.hom x).asIdeal → x ∈ Set.range (fstG I 0 G').left := fun x hx => by
    show x ∈ Set.range (pullback.fst G'.hom (thick R I 0))
    rw [Scheme.Pullback.range_fst]
    exact (range_thick I 0 _).2 hx
  obtain ⟨ψ, hψ⟩ := GlobalTheory.GenericExt.main R G' G ΦK.hom fun x hx => by
    obtain ⟨x, rfl⟩ := hx0 x (by rw [hx, hI]; exact le_rfl)
    obtain ⟨T, g', g, h₁, h₂, -, h₄, -⟩ := H x
    exact ⟨T, g', g, h₁, h₂, h₄⟩
  have eψ : ΦK.hom.left ≫ pullback.fst G.hom (jK R) = pullback.fst G'.hom (jK R) ≫ ψ.left := by
    rw [← hψ]; exact pullback.lift_fst _ _ _
  have hth : ∀ e : ℕ, (fstG I e G').left ≫ ψ.left = (j e).hom.left ≫ (fstG I e G).left := fun e => by
    refine hom_ext_of_flat_family _ _ fun y => ?_
    obtain ⟨x, hx⟩ := hx0 ((fstG I e G').left y) ((range_thick I e _).1 (by
      have : (fstG I e G').left y ∈ Set.range (pullback.fst G'.hom (thick R I e)) := ⟨y, rfl⟩
      rw [Scheme.Pullback.range_fst] at this
      exact this))
    obtain ⟨T, g', g, h₁, h₂, h₃, h₄, h₅⟩ := H x
    have hg : g' ≫ ψ.left = g := by
      let a : Over.mk (g' ≫ G'.hom) ⟶ G := Over.homMk (g' ≫ ψ.left) (by simp)
      let b : Over.mk (g' ≫ G'.hom) ⟶ G := Over.homMk g h₃
      have : IsSchemeTheoreticallyDominant (pullback.fst G'.hom (jK R)) := inferInstance
      have : IsSchemeTheoreticallyDominant (pullback.fst g' (pullback.fst G'.hom (jK R))) := inferInstance
      have := GlobalTheory.over_ext_of_schemeTheoreticallyDominant (a := a) (b := b)
        (pullback.fst g' (pullback.fst G'.hom (jK R))) (by
          have := h₄ _ _ (pullback.snd g' (pullback.fst G'.hom (jK R))) pullback.condition.symm
          rw [eψ] at this
          exact (pullback.condition_assoc _).trans this)
      exact congr(($this).left)
    refine ⟨_, pullback.snd g' (fstG I e G').left, inferInstance, ?_, ?_⟩
    · rw [Scheme.Pullback.range_snd]
      show (fstG I e G').left y ∈ Set.range g'
      rw [← hx]; exact h₂
    · rw [h₅ e _ _ _ pullback.condition.symm, ← pullback.condition_assoc, hg]
  have hth' : ∀ e, (Over.pullback (thick R I e)).map ψ = (j e).hom := fun e => (map_eq_iff I e ψ _).2 (hth e)
  have hmon : IsMonHom ψ := isMonHom_of_thick I (by rw [hI, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ψ
    fun e => hth' e ▸ hj e
  have hK : IsIso ((Over.pullback (jK R)).map ψ) := hψ ▸ inferInstance
  have h0 : IsIso ((Over.pullback (thick R I 0)).map ψ) := hth' 0 ▸ inferInstance
  have w : ψ.left ≫ G.hom = G'.hom := Over.w ψ
  have : IsSeparated (ψ.left ≫ G.hom) := w ▸ inferInstance
  have : LocallyOfFiniteType (ψ.left ≫ G.hom) := w ▸ inferInstance
  have : QuasiCompact (ψ.left ≫ G.hom) := w ▸ inferInstance
  have : IsSeparated ψ.left := .of_comp _ G.hom
  have : LocallyOfFiniteType ψ.left := locallyOfFiniteType_of_comp _ G.hom
  have : QuasiCompact ψ.left := .of_comp _ G.hom
  have : LocallyQuasiFinite ψ.left := LocallyQuasiFinite.of_injective fun x y h => by
    by_cases hx : G'.hom x ∈ Set.range (jK R)
    · exact eq_of_isIso_pullback (jK R) ψ hx h
    · refine eq_of_isIso_pullback (thick R I 0) ψ ((range_thick I 0 _).2 ?_) h
      rw [GlobalTheory.GenericExt.eq_closedPoint_of_not_mem_range R _ hx, hI]; exact le_rfl
  have : IsIso ψ := GlobalTheory.isIso_of_quasiFinite_of_isIso_genericFibre_dvr R (FractionRing R) G' G ψ hmon
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance hK
  exact ⟨asIso ψ, hmon, hψ, hth⟩
end GlobalTheory.FormalExt
