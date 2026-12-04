-- Prove2me | solution 1 for GlobalTheory.GenericTriv.exists_gen_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:51:40.364737+00:00
-- url     : https://prove2.me/submissions/d058e4ee-80ea-4690-b102-1bf9c41e51b8

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Theorems.hex_b6.hex_1d.Thm_GlobalTheory_GenericTriv_cst_spMap
import Theorems.hex_b4.hex_06.Thm_GlobalTheory_GenericTriv_isUnit_cst
import Theorems.hex_36.hex_32.Thm_GlobalTheory_GenericTriv_cst_zero
import Theorems.hex_8e.hex_3a.Thm_GlobalTheory_GenericTriv_exists_ratio
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_GenericTriv_exists_sec_isUnit
import Theorems.hex_aa.hex_70.Thm_GlobalTheory_GenericTriv_exists_unit_dvr
import Theorems.hex_7c.hex_b5.Thm_GlobalTheory_SecSpread_isUnit_cst
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_regular
import Theorems.hex_ff.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dvd_descend
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_div_sec
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.GenericTriv
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.GenericTriv
theorem _root_.solution {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k] (j : R →+* k)
    (hj : Function.Injective j) [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Sp R) [Smooth f]
    [GeometricallyIntegral f] (e : Sp R ⟶ X) (he : e ≫ f = 𝟙 _) (π : Y ⟶ X) (f' : Y ⟶ Sp k)
    (H : IsPullback π f' f (spMap j)) (hs : Function.Surjective f'.appTop.hom) {N : LB X} (hN : N.IsLB)
    (ρ : (N.pull e).Gen) (hρ : ρ.IsGen) (t : (N.pull π).Gen) (ht : t.IsGen) : ∃ u : N.Gen, u.IsGen := by
  have hef : ∀ v, f (e v) = v := fun v => congrArg (fun m : Sp R ⟶ Sp R => m v) he
  have lift : ∀ x : X, (f x).asIdeal = ⊥ → ∃ y, π y = x := fun x hx => by
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback H x (⊥ : PrimeSpectrum k)
      (PrimeSpectrum.ext (hx.trans (Ideal.comap_bot_of_injective j hj).symm))
    exact ⟨y, hy⟩
  let ξ : Sp R := (⊥ : PrimeSpectrum R)
  have hξ : (f (e ξ)).asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal (hef ξ)
  have : Nonempty Y := ⟨(lift _ hξ).choose⟩
  have hflat : j.Flat := by
    let _ := j.toAlgebra
    have : FaithfulSMul R k := (faithfulSMul_iff_algebraMap_injective R k).2 hj
    exact inferInstanceAs (Module.Flat R k)
  obtain ⟨σ, hσ⟩ := exists_sec_isUnit j hflat f π f' H hs hN t ht
  have hσ₁ : ∀ x i, (f x).asIdeal = ⊥ → x ∈ N.U i → IsUnit (gs (𝟙 X) x (N.U i) (σ.f i)) := fun x i hx hi => by
    obtain ⟨y, rfl⟩ := lift x hx
    have := hσ y i hi
    rwa [gs_stalkMap π y _ hi, isUnit_map_iff] at this
  have hσ₂ : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (i : N.ι), (f (r z)).asIdeal = ⊥ → r z ∈ N.U i →
      IsUnit (gs r z (N.U i) (σ.f i)) := fun Z r z i hz hi => by
    rw [gs_stalkMap r z _ hi]
    exact (hσ₁ _ i hz hi).map _
  obtain ⟨c, hc⟩ := exists_ratio hN σ e ρ hρ
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2 c
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := exists_chart hN (e ξ)
    have h := hσ₂ _ (𝟙 _ ≫ e) ξ i hξ hi
    rw [hc _ (𝟙 _) ξ i hi] at h
    exact not_isUnit_zero ((congrArg IsUnit (cst_zero (𝟙 (Sp R)) ξ)).mp (isUnit_of_mul_isUnit_left h))
  have dvd : ∀ i, ∀ x ∈ N.U i, cst f x a ∣ gs (𝟙 X) x (N.U i) (σ.f i) ∧ gs (𝟙 X) x (N.U i) (σ.f i) ∣ cst f x a := by
    intro i x hx
    by_cases h0 : (f x).asIdeal = ⊥
    · refine ⟨IsUnit.dvd ?_, (hσ₁ x i h0 hx).dvd⟩
      obtain ⟨y, rfl⟩ := lift x h0
      have h : IsUnit (cst (π ≫ f) y a) := by
        rw [H.w, cst_spMap]
        exact isUnit_cst _ _ ((map_ne_zero_iff j hj).2 ha).isUnit
      rw [cst, ← gs_pull π f y ⊤ trivial, gs_stalkMap π y (f ⁻¹ᵁ ⊤) trivial, isUnit_map_iff] at h
      exact (congrArg IsUnit (gs_pull (𝟙 X) f (π y) ⊤ trivial _)).mp h
    · let V := Localization.AtPrime (f x).asIdeal
      have : IsDiscreteValuationRing V :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h0 V
      have hg : Function.Injective (algebraMap R V) :=
        IsLocalization.injective V (f x).asIdeal.primeCompl_le_nonZeroDivisors
      have H' := IsPullback.of_hasPullback f (spMap (algebraMap R V))
      have : Flat (spMap (algebraMap R V)) := Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
      obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback H' x (IsLocalRing.closedPoint V)
        (PrimeSpectrum.ext (Localization.AtPrime.comap_maximalIdeal (I := (f x).asIdeal)).symm)
      have hy' : pullback.fst f (spMap (algebraMap R V)) y ∈ N.U i := hy.symm ▸ hx
      obtain ⟨u, hu, h⟩ := exists_unit_dvr (algebraMap R V) hg f _ _ H'.w e
        (H'.lift (spMap (algebraMap R V) ≫ e) (𝟙 _) (by rw [Category.assoc, he]; simp)) (H'.lift_snd _ _ _)
        (H'.lift_fst _ _ _) hN σ ha ρ hc hσ₂ y i hy'
      rw [cst, ← gs_pull _ f y ⊤ trivial, gs_stalkMap _ y _ hy', gs_stalkMap _ y (f ⁻¹ᵁ ⊤) trivial,
        gs_pull (𝟙 X) f _ ⊤ trivial, Category.id_comp] at h
      have d₁ := dvd_descend _ y (Dvd.intro _ h.symm)
      have d₂ := dvd_descend _ y ((dvd_of_eq h).trans (hu.mul_right_dvd.2 dvd_rfl))
      clear h
      generalize pullback.fst f (spMap (algebraMap R V)) y = x' at hy hy' d₁ d₂
      subst hy
      exact ⟨d₁, d₂⟩
  obtain ⟨s, hs'⟩ := exists_div_sec f ha σ fun i x hx => (dvd i x hx).1
  have hu : ∀ i, IsUnit (s.f i) := fun i => X.toRingedSpace.isUnit_of_isUnit_germ _ _ fun x hx => by
    obtain ⟨w, hw⟩ := (dvd i x hx).2
    rw [hs' i, gs_mul _ x _ hx, gs_constFn f _ _ x hx, Category.id_comp, _root_.mul_assoc] at hw
    have h1 := cst_regular f x ha ((_root_.mul_one _).trans hw)
    exact (congrArg IsUnit (gs_eq (𝟙 X) x (N.U i) hx _)).mp (IsUnit.of_mul_eq_one w h1.symm)
  exact ⟨⟨fun i => (hu i).unit⟩, fun i i' => Units.ext (s.compat i i')⟩
end GlobalTheory.GenericTriv
