-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.mem_of_neg_one_mem_of_primeRat_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:23:29.197719+00:00
-- url     : https://prove2.me/submissions/35afb092-9ebc-4e7b-a470-2c62121cafcb

import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
theorem _root_.solution (H : Subgroup ℚˣ) (hneg : -1 ∈ H)
    (hp : ∀ v, primeRat v ∈ H) (a : ℚˣ) : a ∈ H  := by
  have hpr : ∀ p : ℕ, ∀ hp : p.Prime, (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 hp.ne_zero) : ℚˣ) ∈ H := by
    intro p hpp
    have h := hp (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hpp⟩)
    have e : primeRat (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hpp⟩) = Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 hpp.ne_zero) := by
      have hpe : prime (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hpp⟩) = p := congrArg Subtype.val (Equiv.apply_symm_apply Rat.HeightOneSpectrum.primesEquiv ⟨p, hpp⟩)
      apply Units.ext
      simp [primeRat, hpe]
    rwa [e] at h
  have hnat : ∀ n : ℕ, ∀ hn : n ≠ 0, (Units.mk0 (n : ℚ) (Nat.cast_ne_zero.2 hn) : ℚˣ) ∈ H := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro hn; exact absurd rfl hn
    | one => intro _; simpa using H.one_mem
    | prime p hp =>
        intro hn
        have h1 := hpr p hp
        exact h1
    | mul a b iha ihb =>
        intro hn
        have ha : a ≠ 0 := left_ne_zero_of_mul hn
        have hb : b ≠ 0 := right_ne_zero_of_mul hn
        have := H.mul_mem (iha ha) (ihb hb)
        convert this using 1
        apply Units.ext
        simp
  have hq : (a : ℚ) ≠ 0 := a.ne_zero
  have hN : (a : ℚ).num.natAbs ≠ 0 := by
    simpa using Rat.num_ne_zero.mpr hq
  have hD : (a : ℚ).den ≠ 0 := Rat.den_nz _
  have hmemN := hnat _ hN
  have hmemD := hnat _ hD
  have hdiv : ((a : ℚ).num : ℚ) / ((a : ℚ).den : ℚ) = (a : ℚ) := Rat.num_div_den _
  have hDq : ((a : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast hD
  rcases lt_or_ge (a : ℚ).num 0 with h | h
  · have e : a = (-1 : ℚˣ) * Units.mk0 (((a : ℚ).num.natAbs : ℕ) : ℚ) (Nat.cast_ne_zero.2 hN) * (Units.mk0 (((a : ℚ).den : ℕ) : ℚ) (Nat.cast_ne_zero.2 hD))⁻¹ := by
      apply Units.ext
      have : (((a : ℚ).num.natAbs : ℕ) : ℚ) = -((a : ℚ).num : ℚ) := by
        rw [← Int.cast_natCast, ← Int.cast_neg]
        congr 1
        exact Int.ofNat_natAbs_of_nonpos h.le
      simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0, Units.val_inv_eq_inv_val]
      rw [this]
      conv_lhs => rw [← hdiv]
      field_simp
      try ring
    rw [e]
    exact H.mul_mem (H.mul_mem hneg hmemN) (H.inv_mem hmemD)
  · have e : a = Units.mk0 (((a : ℚ).num.natAbs : ℕ) : ℚ) (Nat.cast_ne_zero.2 hN) * (Units.mk0 (((a : ℚ).den : ℕ) : ℚ) (Nat.cast_ne_zero.2 hD))⁻¹ := by
      apply Units.ext
      have : (((a : ℚ).num.natAbs : ℕ) : ℚ) = ((a : ℚ).num : ℚ) := by
        have := Int.natAbs_of_nonneg h
        rw [← Int.cast_natCast]
        congr 1
      simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
      rw [this]
      conv_lhs => rw [← hdiv]
      field_simp
      try ring
    rw [e]
    exact H.mul_mem hmemN (H.inv_mem hmemD)

