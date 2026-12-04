-- Prove2me | solution 1 for GlobalTheory.ThetaClosed.exists_ideal_of_locally
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:39:26.836072+00:00
-- url     : https://prove2.me/submissions/97e71cd5-8c35-410e-8a18-8acd116a3a88

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_9f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBaseStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
noncomputable section
open GlobalTheory GlobalTheory.ThetaClosed
namespace GlobalTheory.ThetaClosed
theorem _root_.solution {R : Type} [CommRing R]
    (Q : ∀ (R' : Type) [CommRing R'], (R →+* R') → Prop)
    (bc : ∀ (R' R'' : Type) [CommRing R'] [CommRing R''] (y : R →+* R') (φ : R' →+* R''), Q R' y → Q R'' (φ.comp y))
    (loc : ∀ (R' : Type) [CommRing R'] (y : R →+* R'), (∀ q : Ideal R', q.IsPrime → ∃ f ∉ q,
      Q (Localization.Away f) ((algebraMap R' _).comp y)) → Q R' y)
    (cl : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal, ∃ I : Ideal R, ∀ (R' : Type) [CommRing R'] (y : R →+* R'),
      IsUnit (y f) → (Q R' y ↔ ∀ r ∈ I, y r = 0)) :
    ∃ 𝔞 : Ideal R, ∀ (R' : Type) [CommRing R'] (y : R →+* R'), Q R' y ↔ ∀ r ∈ 𝔞, y r = 0 := by
  classical
  choose f hf I hI using cl
  have htop : Ideal.span (Set.range f) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    exact hf ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s : Finset (PrimeSpectrum R), Ideal.span (f '' (s : Set _)) = ⊤ := by
    obtain ⟨T, hT, h1⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 htop)
    obtain ⟨s, rfl⟩ := Finset.subset_set_image_iff.1 (by rwa [← Set.image_univ] at hT : (T : Set R) ⊆ f '' Set.univ)
      |>.imp fun _ h => h.2
    exact ⟨s, (Ideal.eq_top_iff_one _).2 (by simpa using h1)⟩
  have star : ∀ (R' : Type) [CommRing R'] (y : R →+* R'), Q R' y → ∀ p, ∀ n ∈ I p, ∃ j : ℕ, y (f p ^ j * n) = 0 := by
    intro R' _ y hy p n hn
    have h := (hI p (Localization.Away (y (f p))) ((algebraMap R' _).comp y)
      (IsLocalization.Away.algebraMap_isUnit (y (f p)))).1 (bc _ _ y _ hy) n hn
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (y (f p))) _ _).1 h
    exact ⟨j, by simpa using hj⟩
  refine ⟨⟨⟨⟨{r | ∀ (R' : Type) [CommRing R'] (y : R →+* R'), Q R' y → y r = 0}, ?_⟩, ?_⟩, ?_⟩,
    fun R' _ y => ⟨fun hy r hr => hr R' y hy, fun hy => ?_⟩⟩
  · intro a b ha hb R' _ y hy
    rw [map_add, ha R' y hy, hb R' y hy, add_zero]
  · intro R' _ y _
    exact map_zero y
  · intro c a ha R' _ y hy
    rw [smul_eq_mul, map_mul, ha R' y hy, mul_zero]
  refine loc R' y fun q hq => ?_
  let p : PrimeSpectrum R := ⟨q.comap y, inferInstance⟩
  refine ⟨y (f p), hf p, ?_⟩
  have hu : IsUnit (((algebraMap R' (Localization.Away (y (f p)))).comp y) (f p)) :=
    IsLocalization.Away.algebraMap_isUnit (y (f p))
  refine (hI p _ _ hu).2 fun n hn => ?_
  have hj : ∀ i, ∃ j : ℕ, algebraMap R (Localization.Away (f i)) (f p ^ j * n) ∈
      (I i).map (algebraMap R (Localization.Away (f i))) := fun i => by
    have hQ := (hI i _ ((Ideal.Quotient.mk ((I i).map (algebraMap R (Localization.Away (f i))))).comp
      (algebraMap R (Localization.Away (f i))))
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f i)) (f i)).map
        (Ideal.Quotient.mk _))).2 fun r hr =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)
    obtain ⟨j, hj⟩ := star _ _ hQ p n hn
    exact ⟨j, Ideal.Quotient.eq_zero_iff_mem.1 hj⟩
  choose j hj using hj
  have key : y (f p ^ s.sup j * n) = 0 := by
    refine hy _ fun R'' _ y' hy' => ?_
    by_contra hne
    have hann : (Submodule.span R'' {y' (f p ^ s.sup j * n)}).annihilator ≠ ⊤ := by
      rw [Ne, Submodule.annihilator_eq_top_iff, Submodule.span_singleton_eq_bot]
      exact hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hann
    have hex : ∃ i ∈ s, y' (f i) ∉ m := by
      by_contra hc
      push Not at hc
      have : Ideal.span (f '' (s : Set _)) ≤ m.comap y' := Ideal.span_le.2 (by
        rintro _ ⟨i, hi, rfl⟩
        exact hc i hi)
      rw [hs, top_le_iff, Ideal.comap_eq_top_iff] at this
      exact hm.ne_top this
    obtain ⟨i, hi, him⟩ := hex
    let z : R →+* Localization.Away (y' (f i)) := (algebraMap R'' _).comp y'
    have hzu : IsUnit (z (f i)) := IsLocalization.Away.algebraMap_isUnit (y' (f i))
    have hz := (hI i _ z hzu).1 (bc _ _ y' _ hy')
    have hker : (I i).map (algebraMap R (Localization.Away (f i))) ≤
        RingHom.ker (IsLocalization.Away.lift (f i) hzu) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.Away.lift_eq]
      exact hz r hr
    have h0 := hker (hj i)
    rw [RingHom.mem_ker, IsLocalization.Away.lift_eq] at h0
    have h1 : z (f p ^ s.sup j * n) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := j) hi)
      rw [hd, add_comm, pow_add, _root_.mul_assoc, map_mul, h0, mul_zero]
    obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (y' (f i))) _ _).1 h1
    exact him (hm.isPrime.mem_of_pow_mem e (hle (Submodule.mem_annihilator_span_singleton _ _ |>.2 he)))
  have := congrArg (algebraMap R' (Localization.Away (y (f p)))) key
  rw [map_zero] at this
  have h2 : ((algebraMap R' (Localization.Away (y (f p)))).comp y) (f p ^ s.sup j * n) = 0 := this
  rw [map_mul, map_pow] at h2
  exact (hu.pow _).mul_right_eq_zero.1 h2
end GlobalTheory.ThetaClosed
