-- Prove2me | solution 1 for Formalism.BasicNotions.FBC.flat_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:28:19.785613+00:00
-- url     : https://prove2.me/submissions/8a7a07f1-58e5-48e5-8661-b76132096fee

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_1a.hex_d5.Thm_Formalism_BasicNotions_FBC_span_inf_span_tower
import Theorems.hex_e2.hex_05.Thm_Formalism_BasicNotions_FBC_length_flat_tower
import Theorems.hex_d3.hex_7f.Thm_Formalism_BasicNotions_FBC_toO_spec
import Theorems.hex_e4.hex_fa.Thm_Formalism_BasicNotions_FBC_toO_injective
import Theorems.hex_2f.hex_06.Thm_Formalism_BasicNotions_FBC_isUnit_toO_iff
import Theorems.hex_f8.hex_c6.Thm_Formalism_BasicNotions_FBC_length_quot_span_dvr
import Theorems.hex_36.hex_13.Thm_Formalism_BasicNotions_FBC_map_toO_eq
import Theorems.hex_fe.hex_5c.Thm_Formalism_BasicNotions_FBC_addVal_toO
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
namespace Formalism.BasicNotions.FBC
theorem _root_.solution {V W ι : Type*} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W]
    (φ : V →+ W) (hφ : ∀ (a : K) x, φ (a • x) = σ a • φ x) (b : Basis ι K V)
    (hb : LinearIndependent Kf (φ ∘ b)) :
    (∀ (N M : Submodule A V), N ≤ M → ∀ (x : A) (r : ℕ),
      w.valuation K (algebraMap A K x) = WithZero.exp (-(r : ℤ)) →
    Module.length O (↥(Submodule.span O (φ '' (M : Set V))) ⧸
        (Submodule.span O (φ '' (N : Set V))).comap (Submodule.span O (φ '' (M : Set V))).subtype) * r =
      (letI : w.asIdeal.IsPrime := w.isPrime
       Module.length (Localization.AtPrime w.asIdeal)
        (LocalizedModule w.asIdeal.primeCompl (↥M ⧸ N.comap M.subtype))) * addVal O (toO w σ hσ x)) ∧
    (∀ (L : Submodule A V) (U : Submodule K V),
      Submodule.span O (φ '' (L : Set V)) ⊓ (Submodule.span Kf (φ '' (U : Set V))).restrictScalars O =
        Submodule.span O (φ '' ((L ⊓ U.restrictScalars A : Submodule A V) : Set V))) := by
  let : w.asIdeal.IsPrime := w.isPrime
  let algKKf : Algebra K Kf := σ.toAlgebra
  let algAO : Algebra A O := (toO w σ hσ).toAlgebra
  let algAKf : Algebra A Kf := ((algebraMap O Kf).comp (toO w σ hσ)).toAlgebra
  have t1 : IsScalarTower A O Kf := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have t2 : IsScalarTower A K Kf := IsScalarTower.of_algebraMap_eq (fun a => toO_spec w σ hσ a)
  let modKW : Module K W := Module.compHom W σ
  have t3 : IsScalarTower K Kf W := ⟨fun k c z => by
    show (σ k * c) • z = σ k • c • z
    rw [mul_smul]⟩
  let modAW : Module A W := Module.compHom W (toO w σ hσ)
  have t4 : IsScalarTower A O W := ⟨fun a c z => by
    show (toO w σ hσ a * c) • z = toO w σ hσ a • c • z
    rw [mul_smul]⟩
  have t5 : IsScalarTower A K W := ⟨fun a k z => by
    show σ (a • k) • z = toO w σ hσ a • σ k • z
    rw [Algebra.smul_def, map_mul, mul_smul, ← toO_spec w σ hσ a, algebraMap_smul]⟩
  have t6 : IsScalarTower A Kf W := ⟨fun a c z => by
    show (algebraMap O Kf (toO w σ hσ a) * c) • z = toO w σ hσ a • c • z
    rw [mul_smul, algebraMap_smul]⟩
  let algLO : Algebra (Localization.AtPrime w.asIdeal) O :=
    (IsLocalization.lift (M := w.asIdeal.primeCompl) (g := toO w σ hσ)
      (fun y => (isUnit_toO_iff w σ hσ y).2 y.2)).toAlgebra
  have t7 : IsScalarTower A (Localization.AtPrime w.asIdeal) O :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq _ a).symm)
  have hmk : ∀ y : Localization.AtPrime w.asIdeal, ∃ (a : A) (s : w.asIdeal.primeCompl),
      y * algebraMap A _ (s : A) = algebraMap A _ a ∧
      algebraMap (Localization.AtPrime w.asIdeal) O y * toO w σ hσ s = toO w σ hσ a := by
    intro y
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj w.asIdeal.primeCompl y
    refine ⟨a, s, h, ?_⟩
    have := congrArg (algebraMap (Localization.AtPrime w.asIdeal) O) h
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    exact this
  have t8 : IsLocalHom (algebraMap (Localization.AtPrime w.asIdeal) O) := ⟨fun y hy => by
    obtain ⟨a, s, h1, h2⟩ := hmk y
    have ha : IsUnit (toO w σ hσ a) := h2 ▸ hy.mul ((isUnit_toO_iff w σ hσ s).2 s.2)
    have ha' : a ∉ w.asIdeal := (isUnit_toO_iff w σ hσ a).1 ha
    have : IsUnit (algebraMap A (Localization.AtPrime w.asIdeal) a) :=
      IsLocalization.map_units _ (⟨a, ha'⟩ : w.asIdeal.primeCompl)
    rw [← h1] at this
    exact isUnit_of_mul_isUnit_left this⟩
  have : IsDiscreteValuationRing (Localization.AtPrime w.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A w.ne_bot _
  have t9 : Module.IsTorsionFree (Localization.AtPrime w.asIdeal) O :=
    Module.IsTorsionFree.of_smul_eq_zero (fun y c h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      refine h.imp_left (fun h0 => ?_)
      obtain ⟨a, s, h1, h2⟩ := hmk y
      rw [h0, zero_mul] at h2
      have ha : a = 0 := toO_injective w σ hσ (by rw [← h2, map_zero])
      rw [ha, map_zero] at h1
      exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units _ s)).1 h1)
  have t10 : Module.Flat (Localization.AtPrime w.asIdeal) O := inferInstance
  let φL : V →ₗ[K] W := { toFun := φ, map_add' := φ.map_add, map_smul' := fun a x => hφ a x }
  have t11 : Module.Flat A O := Module.Flat.trans A (Localization.AtPrime w.asIdeal) O
  refine ⟨?_, fun L U => span_inf_span_tower (IsFractionRing.injective O Kf) φL b hb L U⟩
  intro N M hNM x r hx
  have key := length_flat_tower w.asIdeal (IsFractionRing.injective O Kf) φL b hb N M hNM
  obtain ⟨ϖ, hϖ⟩ := w.intValuation_exists_uniformizer
  have hϖ0 : toO w σ hσ ϖ ≠ 0 := by
    intro h0
    have : ϖ = 0 := toO_injective w σ hσ (by rw [h0, map_zero])
    rw [this, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime w.asIdeal)).map
      (algebraMap (Localization.AtPrime w.asIdeal) O) = Ideal.span {toO w σ hσ ϖ} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal w.asIdeal (Localization.AtPrime w.asIdeal), Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
    exact map_toO_eq w σ hσ ϖ hϖ
  rw [hmax, length_quot_span_dvr _ hϖ0] at key
  rw [addVal_toO w σ hσ ϖ hϖ x r hx]
  have key' : Module.length O (↥(Submodule.span O (φ '' (M : Set V))) ⧸
        (Submodule.span O (φ '' (N : Set V))).comap (Submodule.span O (φ '' (M : Set V))).subtype) = _ := key
  rw [key']
  ring
end Formalism.BasicNotions.FBC
