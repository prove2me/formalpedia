-- Prove2me | solution 1 for UpperTheory.V.CF.bauer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:34.738325+00:00
-- url     : https://prove2.me/submissions/eb8ffb93-0bfb-4256-b9e6-419783d0139d

import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Definitions.hex_b4.hex_b9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CycInertia
import Definitions.hex_88.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_Cheb
import Definitions.hex_34.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_BauerFixIff
import Theorems.hex_76.hex_87.Thm_GroundTheory_Global_stabilizer_eq_zpowers_arithFrobAt
import Theorems.hex_1a.hex_04.Thm_UpperTheory_V_CF_cheb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain IntermediateField UpperTheory.V.Kum UpperTheory.V.CF
open scoped Pointwise
private theorem UpperTheory.V.CF.bauer_fix_iff (K M N : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Field N] [NumberField N] [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N]
    [IsGalois K N] (P : Ideal (𝓞 N)) [P.IsPrime] (hP : P ≠ ⊥) :
    (∀ σ : N ≃ₐ[K] N, σ • P = P → ∀ x : M, σ (algebraMap M N x) = algebraMap M N x) ↔
      (P.under (𝓞 M)).ramificationIdx (𝓞 K) * (P.under (𝓞 M)).inertiaDeg (𝓞 K) = 1 := by
  haveI : IsGalois M N := IsGalois.tower_top_of_isGalois K M N
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  have h1 := Ideal.card_stabilizer_eq (G := N ≃ₐ[K] N) (P.under (𝓞 K)) P
  have h2 := Ideal.card_stabilizer_eq (G := N ≃ₐ[M] N) (P.under (𝓞 M)) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P (N ≃ₐ[K] N),
    Ideal.inertiaDegIn_eq_inertiaDeg _ P (N ≃ₐ[K] N),
    Ideal.ramificationIdx_tower (P.under (𝓞 M)) P, Ideal.inertiaDeg_tower (P.under (𝓞 M)) P] at h1
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P (N ≃ₐ[M] N),
    Ideal.inertiaDegIn_eq_inertiaDeg _ P (N ≃ₐ[M] N)] at h2
  have h3 : Nat.card (MulAction.stabilizer (N ≃ₐ[K] N) P) =
      ((P.under (𝓞 M)).ramificationIdx (𝓞 K) * (P.under (𝓞 M)).inertiaDeg (𝓞 K)) *
        Nat.card (MulAction.stabilizer (N ≃ₐ[M] N) P) := by
    rw [h1, h2]; ring
  let j : MulAction.stabilizer (N ≃ₐ[M] N) P → MulAction.stabilizer (N ≃ₐ[K] N) P :=
    fun σ => ⟨σ.1.restrictScalars K, σ.2⟩
  have hj : Function.Injective j := by
    intro a b e
    apply Subtype.ext
    exact AlgEquiv.restrictScalars_injective K (congrArg Subtype.val e)
  have hpos : 0 < Nat.card (MulAction.stabilizer (N ≃ₐ[M] N) P) := Nat.card_pos
  constructor
  · intro h
    have hs : Function.Surjective j := by
      rintro ⟨σ, hσ⟩
      exact ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (h σ hσ), hσ⟩, rfl⟩
    have := Nat.card_eq_of_bijective j ⟨hj, hs⟩
    rw [h3] at this
    exact (Nat.eq_of_mul_eq_mul_right hpos (by rw [← this, one_mul])).symm
  · intro h σ hσ x
    rw [h, one_mul] at h3
    have hb := (Nat.bijective_iff_injective_and_card j).2 ⟨hj, h3.symm⟩
    obtain ⟨τ, hτ⟩ := hb.2 ⟨σ, hσ⟩
    have : σ = τ.1.restrictScalars K := (congrArg Subtype.val hτ).symm
    rw [this]
    exact τ.1.commutes x
private theorem UpperTheory.V.CF.bauer_fix (K A C N : Type) [Field K] [NumberField K] [Field A] [NumberField A]
    [Field C] [NumberField C] [Field N] [NumberField N] [Algebra K A] [Algebra K C] [Algebra K N]
    [Algebra A N] [Algebra C N] [IsScalarTower K A N] [IsScalarTower K C N] [IsGalois K C] [IsGalois K N]
    (T : Set (HeightOneSpectrum (𝓞 K))) (hT : T.Finite)
    (h : ∀ v ∉ T, GroundTheory.Global.SplitsCompletely C v → GroundTheory.Global.SplitsCompletely A v)
    (σ : Gal(N/K)) (hσ : ∀ x : C, σ (algebraMap C N x) = algebraMap C N x) (x : A) :
    σ (algebraMap A N x) = algebraMap A N x := by
  obtain ⟨v, hv, w, hw, he, hF⟩ := cheb K N σ T hT
  haveI := w.isPrime
  haveI := v.isPrime
  have hst := GroundTheory.Global.stabilizer_eq_zpowers_arithFrobAt v w he
  have hσF : σ = arithFrobAt (𝓞 K) Gal(N/K) w.asIdeal := by
    haveI : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := (Ideal.ramificationIdx_eq_one_iff ..).1 he
    have h1 := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hF
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(N/K) w.asIdeal) (Ideal.primeCompl_le_nonZeroDivisors _)
    refine AlgEquiv.ext fun y => ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 N) y
    have h2 : ∀ a : 𝓞 N, σ (algebraMap (𝓞 N) N a) =
        (arithFrobAt (𝓞 K) Gal(N/K) w.asIdeal) (algebraMap (𝓞 N) N a) := fun a =>
      congrArg (algebraMap (𝓞 N) N) (DFunLike.congr_fun h1 a)
    rw [map_div₀, map_div₀, h2, h2]
  rw [← hσF] at hst
  have hC : (w.asIdeal.under (𝓞 C)).ramificationIdx (𝓞 K) * (w.asIdeal.under (𝓞 C)).inertiaDeg (𝓞 K) = 1 := by
    refine (bauer_fix_iff K C N w.asIdeal w.ne_bot).1 fun τ hτ y => ?_
    have hτ' : τ ∈ Subgroup.zpowers σ := hst ▸ (MulAction.mem_stabilizer_iff.2 hτ)
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(N/K) (algebraMap C N y) :=
      Subgroup.zpowers_le.2 (hσ y)
    exact this hτ'
  have hsC : GroundTheory.Global.SplitsCompletely C v := by
    intro u hu
    haveI := u.isPrime
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal _ Gal(C/K),
      ← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal _ Gal(C/K)] at hC ⊢
    exact mul_eq_one.1 hC
  have hA := h v hv hsC (w.under (𝓞 A)) (inferInstanceAs ((w.asIdeal.under (𝓞 A)).LiesOver v.asIdeal))
  refine (bauer_fix_iff K A N w.asIdeal w.ne_bot).2 ?_ σ hF.mem_stabilizer x
  exact mul_eq_one.2 hA
end

set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField UpperTheory.V.Kum UpperTheory.V.CF
open scoped Pointwise
namespace UpperTheory.V.CF
theorem _root_.solution :
    ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] (A C : IntermediateField K Ω) [NumberField A] [NumberField C] [IsGalois K A] [IsGalois K C] (T : Set (HeightOneSpectrum (𝓞 K))), T.Finite → (∀ v ∉ T, GroundTheory.Global.SplitsCompletely C v → GroundTheory.Global.SplitsCompletely A v) → A ≤ C := by
  intro K Ω _ _ _ _ A C _ _ _ _ T hT h
  let N : IntermediateField K Ω := A ⊔ C
  haveI : NumberField N := NumberField.of_module_finite K N
  haveI : IsGalois K N := { to_isSeparable := inferInstance, to_normal := IntermediateField.normal_sup K Ω A C }
  letI : Algebra A N := (IntermediateField.inclusion (le_sup_left : A ≤ N)).toRingHom.toAlgebra
  letI : Algebra C N := (IntermediateField.inclusion (le_sup_right : C ≤ N)).toRingHom.toAlgebra
  haveI : IsScalarTower K A N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K C N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsGalois C N := IsGalois.tower_top_of_isGalois K C N
  intro x hx
  have : algebraMap A N ⟨x, hx⟩ ∈ (⊥ : IntermediateField C N) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro τ
    exact bauer_fix K A C N T hT h (τ.restrictScalars K) τ.commutes ⟨x, hx⟩
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 this
  have : (y : Ω) = x := congrArg Subtype.val hy
  exact this ▸ y.2
end UpperTheory.V.CF
