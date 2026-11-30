-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_i
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:30.381043+00:00
-- url     : https://prove2.me/submissions/b1fe2c91-7410-4392-ae5c-b6e082d7005d

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
attribute [local instance] cyc
attribute [local instance] cm
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution : ∃ ω : 𝓞 Ki, ω - cj ω = 2 * ω ∧ ω ≠ 0 ∧ ∀ a, ω - cj ω ∣ a - cj a := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ Ki
  haveI : IsCyclotomicExtension {2 ^ 2} ℚ Ki := cyc
  have hζ' : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 ℚ Ki) (2 ^ 2) := hζ
  set ω : 𝓞 Ki := hζ'.toInteger with hω
  have htop : Algebra.adjoin ℤ {ω} = ⊤ := by
    have := hζ'.integralPowerBasisOfPrimePow.adjoin_gen_eq_top
    rwa [IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen] at this
  have hdvd : ∀ a, ω - cj ω ∣ a - cj a := by
    intro a
    have ha : a ∈ Algebra.adjoin ℤ {ω} := htop ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]
    | algebraMap r => simp
    | add x y _ _ hx hy => rw [map_add, add_sub_add_comm]; exact dvd_add hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul, show x * y - cj x * cj y = (x - cj x) * y + cj x * (y - cj y) by ring]
      exact dvd_add (hx.mul_right _) (hy.mul_left _)
  have hsq : ω ^ 2 = -1 := by
    have h := hζ'.toInteger_isPrimitiveRoot
    exact (h.pow (by norm_num) (show 2 ^ 2 = 2 * 2 by norm_num)).eq_neg_one_of_two_right
  have hne : ω - cj ω ≠ 0 := by
    intro h
    apply IsCMField.complexConj_ne_one Ki
    have h1 : ∀ a : 𝓞 Ki, IsCMField.complexConj Ki (a : Ki) = a := fun a => by
      have := hdvd a
      rw [h, zero_dvd_iff, sub_eq_zero] at this
      conv_rhs => rw [this]
      exact (IsCMField.coe_ringOfIntegersComplexConj Ki a).symm
    refine AlgEquiv.ext fun x => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 Ki) x
    rw [map_div₀]
    exact congrArg₂ (· / ·) (h1 a) (h1 b)
  have hsq' : cj ω ^ 2 = -1 := by rw [← map_pow, hsq, map_neg, map_one]
  have : (ω - cj ω) * (ω + cj ω) = 0 := by linear_combination hsq - hsq'
  have h3 := (mul_eq_zero.1 this).resolve_left hne
  refine ⟨ω, by linear_combination -h3, fun h => by simp [h] at hsq, hdvd⟩
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
