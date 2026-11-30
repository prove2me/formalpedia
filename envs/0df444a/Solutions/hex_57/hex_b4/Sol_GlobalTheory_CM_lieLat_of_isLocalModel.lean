-- Prove2me | solution 1 for GlobalTheory.CM.lieLat_of_isLocalModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:49:42.199971+00:00
-- url     : https://prove2.me/submissions/9ce0f279-ab3a-40e3-a107-df8fcabb50a0

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebraStatement
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeOfIsLocalModelAtPrime
import Theorems.hex_ef.hex_79.Thm_GlobalTheory_LocModelLie_exists_ringHom
import Theorems.hex_2e.hex_16.Thm_GlobalTheory_LocModelLie_isLocalization
import Theorems.hex_2d.hex_d6.Thm_GlobalTheory_LocModelLie_exists_iso_of_models
import Theorems.hex_22.hex_b8.Thm_GlobalTheory_LocModelLie_eq_dualMapR
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_QuadraticZeta_exists_ringHom
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_64.hex_32.Thm_GlobalTheory_T_lieLattice_localization_modelLieAlgebra
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM
open LocModelLie
namespace GlobalTheory.CM
theorem _root_.solution : HomExtDvr → ∀ (K : Type) [Field K] [NumberField K] (P : Out.PolAV (Sp (𝓞 K))) (F : GenFib P) (hg rig hr th hth) (𝔭 : HeightOneSpectrum (𝓞 K)) (a : K) (M : Matrix (Fin F.P₀.g) (Fin F.P₀.g) K), KeyPow.IsLocalModel (F.key hg rig hr th hth) 𝔭 a M → (∀ i, ∃ s : 𝓞 K, s ∉ 𝔭.asIdeal ∧ s • M i ∈ F.lieLat) ∧ ∀ c ∈ F.lieLat, ∃ s : 𝓞 K, s ∉ 𝔭.asIdeal ∧ s • c ∈ Submodule.span (𝓞 K) (Set.range fun i => M i) := by
  intro hE K _ _ P F hg rig hr th hth 𝔭 a M
    ⟨R, _, _, _, _, _, y, th', hth', v', hv', hR, _, hM, ψ, _, _, hgg, Φ, hψ, _, _, _, hΦ₁, hΦ₂, hv⟩
  obtain ⟨f, hf⟩ := exists_ringHom (K := K) (R := R)
  letI : Algebra (𝓞 K) R := f.toAlgebra
  haveI : IsScalarTower (𝓞 K) R K := IsScalarTower.of_algebraMap_eq fun x => (hf x).symm
  haveI := isLocalization 𝔭 hR
  obtain rfl := eq_dualMapR _ Φ hΦ₁ hΦ₂
  change F.P₀.g = y.P.g at hgg
  change IsGrpPullback F.P₀.A y.P.A (spMap (algebraMap R K)) ψ at hψ
  have hc : spMap (algebraMap (𝓞 K) K) = spMap (algebraMap R K) ≫ spMap (algebraMap (𝓞 K) R) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) R K]
    exact Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _)
  have hF := F.fib.2.1.congr hc rfl
  have hp := isGrpPullback_pullback P.A (spMap (algebraMap (𝓞 K) R))
  let ψ' := hp.1.lift F.φ (F.P₀.A.hom ≫ spMap (algebraMap R K)) (by rw [hF.1.w, Category.assoc])
  have hψ' : ψ' ≫ pullback.fst _ _ = F.φ := hp.1.lift_fst _ _ _
  obtain ⟨e, he, hψe⟩ := exists_iso_of_models hE R K y.P.A _ (isSemiAbelian_of_isAbelianScheme _ y.P.isAb)
    (IsSemiAbelian.pullback _ _ (isSemiAbelian_of_isAbelianScheme _ P.isAb)) F.P₀.A hψ
    (IsGrpPullback.cancel hp (hF.congr rfl hψ'.symm) (hp.1.lift_snd _ _ _))
  have hb : IsLieBasis fun i : Fin F.P₀.g => y.v (i.cast hgg) := by
    have : ∀ (n : ℕ) (h : n = y.P.g), IsLieBasis fun i : Fin n => y.v (i.cast h) := by
      rintro _ rfl
      exact y.basis
    exact this _ _
  obtain ⟨h₁, h₂⟩ := GlobalTheory.T.lieLattice_localization_modelLieAlgebra K P F R 𝔭.asIdeal.primeCompl y.P.A (e.hom.left ≫ pullback.fst _ _) ψ _ v' M
    (((isGrpPullback_of_iso e).comp hp).congr (Category.id_comp _) rfl) hψ
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) hψe).trans hψ')) hb (fun i => ⟨hv i, hM i⟩)
  refine ⟨h₁, fun c hc => ?_⟩
  obtain ⟨b, rfl⟩ := h₂ c hc
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔭.asIdeal.primeCompl b
  refine ⟨s, s.2, ?_⟩
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨t, ht⟩ := hs i
  have : (s : 𝓞 K) • algebraMap R K (b i) • M i = t • M i := by
    have e : algebraMap (𝓞 K) K t = algebraMap (𝓞 K) K s * algebraMap R K (b i) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) R K t, ht, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply]
    rw [← algebraMap_smul K t, e, mul_smul, algebraMap_smul K (s : 𝓞 K)]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.CM
