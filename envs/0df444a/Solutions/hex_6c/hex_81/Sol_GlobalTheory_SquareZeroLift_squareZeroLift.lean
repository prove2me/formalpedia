-- Prove2me | solution 1 for GlobalTheory.SquareZeroLift.squareZeroLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:22:40.139203+00:00
-- url     : https://prove2.me/submissions/8462e58a-3c95-4263-9c1c-01e8488646f9

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_SquareZeroLift_pow_dvd_of_weaklyRegular
import Theorems.hex_66.hex_38.Thm_GlobalTheory_SquareZeroLift_existsUnique_lifts
import Theorems.hex_4c.hex_06.Thm_GlobalTheory_SquareZeroLift_toAway_apply
import Theorems.hex_35.hex_fd.Thm_GlobalTheory_SquareZeroLift_isUnit_toAway
import Theorems.hex_4a.hex_85.Thm_GlobalTheory_SquareZeroLift_toMulLeft_apply
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_SquareZeroLift_toMulRight_apply
import Theorems.hex_74.hex_42.Thm_GlobalTheory_SquareZeroLift_toMulLeft_comp
import Theorems.hex_6c.hex_89.Thm_GlobalTheory_SquareZeroLift_toMulRight_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.SquareZeroLift
open RingTheory.Sequence
namespace GlobalTheory.SquareZeroLift
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (A : Type) [CommRing A] [Algebra R A],
    (∀ g ∈ maximalIdeal R, Algebra.FormallyEtale (Localization.Away g)
      (TensorProduct R (Localization.Away g) A)) →
    ∀ (S T : Type) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T],
    ReciprocityTheory.CA.ModDepthGE R S 2 → ReciprocityTheory.CA.ModDepthGE R T 1 →
    ∀ (π : S →ₐ[R] T), Function.Surjective π → RingHom.ker π ^ 2 = ⊥ →
    ∀ (φ : A →ₐ[R] T), ∃ ψ : A →ₐ[R] S, π.comp ψ = φ := by
  intro R _ _ A _ _ hA S T _ _ _ _ hS hT π hπ hI φ
  obtain ⟨rs, hlen, hmem, hreg⟩ := hS
  obtain ⟨x, y, rfl⟩ : ∃ x y, rs = [x, y] := by
    match rs, hlen with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  have hxm : x ∈ maximalIdeal R := hmem x (by simp)
  have hym : y ∈ maximalIdeal R := hmem y (by simp)
  have hw := hreg.toIsWeaklyRegular
  have hx : IsSMulRegular S x := ((isWeaklyRegular_cons_iff S x [y]).1 hw).1
  obtain ⟨rs', hlen', hmem', hreg'⟩ := hT
  obtain ⟨z, rfl⟩ : ∃ z, rs' = [z] := by
    match rs', hlen' with
    | [z], _ => exact ⟨z, rfl⟩
  have hzm : z ∈ maximalIdeal R := hmem' z (by simp)
  have hz : IsSMulRegular T z := ((isWeaklyRegular_cons_iff T z []).1 hreg'.toIsWeaklyRegular).1
  have EU := fun (g : R) (hg : g ∈ maximalIdeal R) =>
    existsUnique_lifts π φ hπ hI g (hA g hg) (toAway S g) (isUnit_toAway S g)
  obtain ⟨αx, hαx, -⟩ := EU x hxm
  obtain ⟨αy, hαy, -⟩ := EU y hym
  obtain ⟨αz, hαz, -⟩ := EU z hzm

  have hxy : (toMulLeft S x y).comp αx = (toMulRight S x y).comp αy := by
    obtain ⟨β, -, hβ⟩ := EU (x * y) (Ideal.mul_mem_right _ _ hxm)
    have h1 := Lifts.comp π φ hαx (toMulLeft S x y)
    have h2 := Lifts.comp π φ hαy (toMulRight S x y)
    rw [toMulLeft_comp] at h1
    rw [toMulRight_comp] at h2
    rw [hβ _ h1, hβ _ h2]
  have hzx : (toMulLeft S z x).comp αz = (toMulRight S z x).comp αx := by
    obtain ⟨β, -, hβ⟩ := EU (z * x) (Ideal.mul_mem_right _ _ hzm)
    have h1 := Lifts.comp π φ hαz (toMulLeft S z x)
    have h2 := Lifts.comp π φ hαx (toMulRight S z x)
    rw [toMulLeft_comp] at h1
    rw [toMulRight_comp] at h2
    rw [hβ _ h1, hβ _ h2]

  have glue : ∀ a, ∃ v : S, αx a = toAway S x v := by
    intro a
    obtain ⟨⟨s, m⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R S x)) (αx a)
    obtain ⟨⟨s', m'⟩, hs'⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R S y)) (αy a)
    obtain ⟨n, hn⟩ := m.2
    obtain ⟨k, hk⟩ := m'.2
    have hP : toMulLeft S x y (αx a) = toMulRight S x y (αy a) := by
      have := congrArg (fun f => f a) hxy
      simpa only [AlgHom.comp_apply] using this
    have e1 := congrArg (toMulLeft S x y) hs
    have e2 := congrArg (toMulRight S x y) hs'
    rw [map_mul (toMulLeft S x y), toMulLeft_apply, toMulLeft_apply] at e1
    rw [map_mul (toMulRight S x y), toMulRight_apply, toMulRight_apply] at e2
    have e3 : algebraMap S (Localization.Away (algebraMap R S (x * y))) (s * m') =
        algebraMap S _ (s' * m) := by
      rw [map_mul (algebraMap S (Localization.Away (algebraMap R S (x * y)))),
        map_mul (algebraMap S (Localization.Away (algebraMap R S (x * y)))), ← e1, ← e2, hP]; ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (algebraMap R S (x * y))) _).1 e3
    obtain ⟨j, hj⟩ := c.2
    simp only at hn hk hj
    rw [← hj, ← hn, ← hk] at hc
    try rw [map_mul (algebraMap R S)] at hc
    rw [mul_pow] at hc
    have hc2 : (algebraMap R S y) ^ (j + k) * s =
        (algebraMap R S x) ^ n * ((algebraMap R S y) ^ j * s') := by
      apply hx.pow j
      simp only [Algebra.smul_def, map_pow]
      linear_combination hc
    obtain ⟨v, hv⟩ := pow_dvd_of_weaklyRegular x y hw n (j + k) s ((algebraMap R S y) ^ j * s')
      (by simpa only [Algebra.smul_def, map_pow] using hc2)
    refine ⟨v, ?_⟩
    have hu : IsUnit (algebraMap S (Localization.Away (algebraMap R S x)) ((algebraMap R S x) ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (algebraMap R S x)).pow n
    rw [toAway_apply]
    apply hu.mul_right_cancel
    simp only at hs
    rw [← hn] at hs
    rw [hs, hv, Algebra.smul_def, map_mul, map_pow, mul_comm]

  have hinj : Function.Injective (toAway S x) := by
    show Function.Injective (algebraMap S (Localization.Away (algebraMap R S x)))
    apply IsLocalization.injective (M := Submonoid.powers (algebraMap R S x))
    intro c hc
    obtain ⟨n, rfl⟩ := hc
    rw [mem_nonZeroDivisors_iff]
    constructor
    · intro t ht
      apply hx.pow n
      simp only [Algebra.smul_def, map_pow, smul_zero]
      simpa [mul_comm] using ht
    · intro t ht
      apply hx.pow n
      simp only [Algebra.smul_def, map_pow, smul_zero]
      simpa [mul_comm] using ht
  let ψ : A →ₐ[R] S := ((AlgEquiv.ofInjective (toAway S x) hinj).symm : _ →ₐ[R] S).comp
    (αx.codRestrict (toAway S x).range (fun a => by
      obtain ⟨v, hv⟩ := glue a
      exact ⟨v, hv.symm⟩))
  have hψ : ∀ a, toAway S x (ψ a) = αx a := by
    intro a
    have h := congrArg Subtype.val ((AlgEquiv.ofInjective (toAway S x) hinj).apply_symm_apply
      ⟨αx a, by obtain ⟨v, hv⟩ := glue a; exact ⟨v, hv.symm⟩⟩)
    rw [AlgEquiv.ofInjective_apply] at h
    exact h

  have hαzψ : ∀ a, αz a = toAway S z (ψ a) := by
    intro a
    have h1 : toMulLeft S z x (αz a) = toMulLeft S z x (toAway S z (ψ a)) := by
      have := congrArg (fun f => f a) hzx
      simp only [AlgHom.comp_apply] at this
      rw [this, ← hψ a, toAway_apply, toAway_apply, toMulRight_apply, toMulLeft_apply]
    rw [← sub_eq_zero]
    set w := αz a - toAway S z (ψ a) with hwdef
    have hw0 : toMulLeft S z x w = 0 := by rw [hwdef, map_sub, h1, sub_self]
    obtain ⟨⟨s0, m0⟩, hs0⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R S z)) w
    simp only at hs0
    have e0 : algebraMap S (Localization.Away (algebraMap R S (z * x))) s0 =
        algebraMap S _ 0 := by
      rw [map_zero, ← toMulLeft_apply, ← hs0, map_mul (toMulLeft S z x), hw0, zero_mul]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (algebraMap R S (z * x))) _).1 e0
    obtain ⟨j, hj⟩ := c.2
    simp only at hj
    rw [← hj, mul_zero] at hc
    try rw [map_mul (algebraMap R S)] at hc
    rw [mul_pow] at hc
    have hzs : (algebraMap R S z) ^ j * s0 = 0 := by
      apply hx.pow j
      simp only [Algebra.smul_def, map_pow, mul_zero]
      linear_combination hc
    have hu : IsUnit (algebraMap S (Localization.Away (algebraMap R S z)) ((algebraMap R S z) ^ j)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (algebraMap R S z)).pow j
    have hs00 : algebraMap S (Localization.Away (algebraMap R S z)) s0 = 0 := by
      apply hu.mul_left_cancel
      rw [← map_mul, hzs, map_zero, mul_zero]
    obtain ⟨n, hn⟩ := m0.2
    simp only at hn
    have hu' : IsUnit (algebraMap S (Localization.Away (algebraMap R S z)) (m0 : S)) := by
      rw [← hn, map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (algebraMap R S z)).pow n
    apply hu'.mul_right_cancel
    rw [hs0, hs00, zero_mul]

  refine ⟨ψ, ?_⟩
  ext a
  obtain ⟨s, hs⟩ := hπ (φ a)
  have h := hαz a s hs
  rw [hαzψ a, ← map_sub] at h
  change algebraMap S (Localization.Away (algebraMap R S z)) (ψ a - s) ∈
    Ideal.map (algebraMap S (Localization.Away (algebraMap R S z))) (RingHom.ker π) at h
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (algebraMap R S z))] at h
  obtain ⟨⟨i, m⟩, hm⟩ := h
  simp only at hm
  rw [← map_mul] at hm
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap R S z)) _).1 hm
  have hker : π ((c : S) * ((ψ a - s) * m)) = 0 := by
    rw [hc, map_mul, RingHom.mem_ker.1 i.2, mul_zero]
  obtain ⟨j, hj⟩ := c.2
  obtain ⟨k, hk⟩ := m.2
  simp only at hj hk
  rw [← hj, ← hk, map_mul, map_mul, map_pow, map_pow, AlgHom.commutes, map_sub, hs] at hker
  have : π (ψ a) - φ a = 0 := by
    apply hz.pow (j + k)
    simp only [Algebra.smul_def, map_pow, smul_zero]
    linear_combination hker
  rw [AlgHom.comp_apply]
  exact sub_eq_zero.1 this
end GlobalTheory.SquareZeroLift
