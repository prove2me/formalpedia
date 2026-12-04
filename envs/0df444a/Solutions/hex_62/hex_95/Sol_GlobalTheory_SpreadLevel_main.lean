-- Prove2me | solution 1 for GlobalTheory.SpreadLevel.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:31:12.058152+00:00
-- url     : https://prove2.me/submissions/5dc700e6-3fa0-4df4-aaea-730ce6c562e3

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_cb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueSectionOfDense
import Definitions.hex_2e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MorphismsGenericSpreadOut
import Definitions.hex_fe.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelEndomorphismsSpreadOverBasicOpen
import Theorems.hex_1c.hex_d3.Thm_GlobalTheory_SpreadLevel_unitS_comp
import Theorems.hex_b7.hex_1e.Thm_GlobalTheory_SpreadLevel_unitS_spMap_pow
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SpreadLevel_exists_extension
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_morphisms_generic_spread_out
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SpreadLevel
namespace GlobalTheory.SpreadLevel
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (o : Type) [CommRing o] (g k : ℕ) (J : Type) (b : TBase o k) [Finite J] (R K : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K] (β : o →+* R) (t : TObj g k J b (spMap (algebraMap R K) ≫ spMap β)) (P' : Out.PolAV (Sp R)) (φ : t.A.left ⟶ P'.A.left), P'.g = g → IsGrpPullback t.A P'.A (spMap (algebraMap R K)) φ → LBIso t.L (P'.L.pull φ) → ∃ (f : R) (_ : f ≠ 0) (t' : TObj g k J b (spMap (algebraMap R (Localization.Away f)) ≫ spMap β)) (ψ : Localization.Away f →+* K), ψ.comp (algebraMap R _) = algebraMap R K ∧ TMap t t' (spMap ψ) := by
  intro hL _ o _ g k J b _ R K _ _ _ _ _ _ β t P' φ hg hφ hφL
  have := P'.isAb.proper
  have := P'.isAb.smooth
  let e : pullback P'.A.hom (spMap (algebraMap R K)) ⟶ t.A.left :=
    hφ.1.lift (pullback.fst _ _) (pullback.snd _ _) pullback.condition
  have e₁ : e ≫ φ = pullback.fst _ _ := hφ.1.lift_fst _ _ _
  have e₂ : e ≫ t.A.hom = pullback.snd _ _ := hφ.1.lift_snd _ _ _
  let e' : t.A.left ⟶ pullback P'.A.hom (spMap (algebraMap R K)) := pullback.lift φ t.A.hom hφ.1.w
  have ee : e' ≫ e = 𝟙 _ := by
    apply hφ.1.hom_ext
    · rw [Category.assoc, e₁, Category.id_comp]; exact pullback.lift_fst _ _ _
    · rw [Category.assoc, e₂, Category.id_comp]; exact pullback.lift_snd _ _ _
  have wpt : ∀ i, (t.pt i).left ≫ t.A.hom = 𝟙 (Sp K) := fun i => Over.w (t.pt i)
  let v : Fin (2 * g) ⊕ J → (t.A.left ⟶ t.A.left) :=
    Sum.elim (fun i => t.A.hom ≫ (t.pt i).left) (fun j => (t.act j).left)
  have hv : ∀ i, v i ≫ t.A.hom = t.A.hom := by
    rintro (i | j)
    · exact (Category.assoc _ _ _).trans ((congrArg (t.A.hom ≫ ·) (wpt i)).trans (Category.comp_id _))
    · exact Over.w (t.act j)
  obtain ⟨f, hf, u', hu'⟩ := GlobalTheory.morphisms_generic_spread_out R K P'.A.left P'.A.left P'.A.hom P'.A.hom (Fin (2 * g) ⊕ J)
    (fun i => e ≫ v i ≫ φ) inferInstance inferInstance inferInstance (fun i => by
      rw [Category.assoc, Category.assoc, hφ.1.w, ← Category.assoc (v i), hv, ← Category.assoc, e₂,
        pullback.condition])
  have hfK : IsUnit (algebraMap R K f) :=
    IsUnit.mk0 _ fun h0 => hf (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  let ψ : Localization.Away f →+* K := IsLocalization.Away.lift f hfK
  have hψ : ψ.comp (algebraMap R _) = algebraMap R K := IsLocalization.Away.lift_comp f hfK
  have hψs : spMap ψ ≫ spMap (algebraMap R (Localization.Away f)) = spMap (algebraMap R K) := by
    rw [← hψ]; exact (Spec.map_comp _ _).symm
  have hle : Submonoid.powers f ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hf
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hle
  have hψi : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨r, m⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) x
    have h₁ := congrArg ψ h
    rw [map_mul, hx, zero_mul, ← RingHom.comp_apply, hψ] at h₁
    have h₂ : r = 0 := IsFractionRing.injective R K (h₁.symm.trans (map_zero _).symm)
    rw [h₂, map_zero] at h
    exact (IsLocalization.map_units (Localization.Away f) m).mul_left_eq_zero.1 h
  have : IsSchemeTheoreticallyDominant (spMap ψ) :=
    ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective _ hψi
  have : PreconnectedSpace (Sp (Localization.Away f)) :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum (Localization.Away f)))
  have hprim := b.prim K ((algebraMap R K).comp β)
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by
    have := b.unit.map β
    rw [h0, Nat.cast_zero, map_zero] at this
    exact not_isUnit_zero this
  have hζ : unitS (spMap (algebraMap R (Localization.Away f)) ≫ spMap β) b.ζ ^ k = 1 := by
    rw [unitS_comp, ← map_pow, unitS_spMap_pow β b.ζ k (IsFractionRing.injective R K (by
      rw [map_pow, map_one]; exact hprim.pow_eq_one)), map_one]
  obtain ⟨P, χ, hχ₀, hgP, hm, c, hc⟩ := hL.polBaseChange _ _ (spMap (algebraMap R (Localization.Away f))) P'
  have hχ : IsGrpPullback P.A P'.A (spMap (algebraMap R (Localization.Away f))) χ :=
    ⟨hχ₀, fun T x y x₀ y₀ hx hy => by
      rw [(Over.OverMorphism.ext hx : x₀ = Out.toBase hχ₀.w x), (Over.OverMorphism.ext hy : y₀ = Out.toBase hχ₀.w y),
        ← hm]
      rfl⟩
  let w : t.A.left ⟶ P.A.left := hχ₀.lift φ (t.A.hom ≫ spMap ψ) (by rw [Category.assoc, hψs, hφ.1.w])
  have w₁ : w ≫ χ = φ := hχ₀.lift_fst _ _ _
  have w₂ : w ≫ P.A.hom = t.A.hom ≫ spMap ψ := hχ₀.lift_snd _ _ _
  have hw : IsGrpPullback t.A P.A (spMap ψ) w := hχ.cancel (hφ.congr hψs.symm w₁.symm) w₂
  have hwL : LBIso t.L (P.L.pull w) :=
    hφL.trans t.isLB (pull_isLB P'.isLB _) (pull_isLB P.isLB _)
      (LBIso.chartPull (chartPullSame P'.L (fun _ : PUnit => φ) (fun _ : PUnit => χ) (fun _ => 1) w fun _ => w₁.symm)
        (chartPullPull P.L w w rfl) ⟨c, hc⟩)
  let d : P.A.left ⟶ pullback P'.A.hom (spMap (algebraMap R (Localization.Away f))) := pullback.lift χ P.A.hom hχ₀.w
  have d₁ : d ≫ pullback.fst _ _ = χ := pullback.lift_fst _ _ _
  let v' : Fin (2 * g) ⊕ J → (P.A ⟶ P.A) := fun i => Over.homMk (hχ₀.lift (d ≫ u' i) P.A.hom (by
    rw [Category.assoc, (hu' i).1, ← Category.assoc, d₁, hχ₀.w])) (hχ₀.lift_snd _ _ _)
  have hv' : ∀ i, v i ≫ w = w ≫ (v' i).left := fun i => by
    have a₁ : (v' i).left ≫ χ = d ≫ u' i := hχ₀.lift_fst _ _ _
    have a₂ := (hu' i).2 (e ≫ w ≫ d) (by rw [Category.assoc, Category.assoc, d₁, w₁, e₁])
    apply hχ₀.hom_ext
    · rw [Category.assoc, Category.assoc, w₁, a₁]
      have a₃ := congrArg (e' ≫ ·) a₂
      simp only [← Category.assoc, ee, Category.id_comp] at a₃
      rw [← a₃, Category.assoc]
    · rw [Category.assoc, Category.assoc, Over.w (v' i), w₂, ← Category.assoc, hv]
  have z₁ : eSec P.A ≫ P.A.hom = 𝟙 _ := Over.w η[P.A]
  have z₂ : eSec t.A ≫ t.A.hom = 𝟙 _ := Over.w η[t.A]
  refine ⟨f, hf, ?_⟩
  obtain ⟨t', ht'⟩ := exists_extension hL (spMap (algebraMap R (Localization.Away f)) ≫ spMap β) (spMap ψ)
    (by rw [← Category.assoc, hψs]) hk hζ t P w (hgP.trans hg) hw hwL
    (fun i => Over.homMk (eSec P.A ≫ (v' (.inl i)).left) (by
      show (eSec P.A ≫ (v' (.inl i)).left) ≫ P.A.hom = 𝟙 _
      rw [Category.assoc, Over.w (v' _), z₁]))
    (fun i => by
      show (t.pt i).left ≫ w = spMap ψ ≫ eSec P.A ≫ (v' (.inl i)).left
      refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
      refine (congrArg (· ≫ (v' (.inl i)).left) (PolBaseChange.eSec_comm hw).symm).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (eSec t.A ≫ ·) (hv' (.inl i)).symm).trans ?_)
      show eSec t.A ≫ (t.A.hom ≫ (t.pt i).left) ≫ w = _
      rw [Category.assoc, ← Category.assoc, z₂]
      exact Category.id_comp _)
    (fun j => v' (.inr j)) (fun j => hv' (.inr j))
  exact ⟨t', ψ, hψ, ht'⟩
end GlobalTheory.SpreadLevel
