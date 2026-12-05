-- Prove2me | solution 1 for GlobalTheory.T.norm_sum_frobenius_gcd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:12:10.983264+00:00
-- url     : https://prove2.me/submissions/c137026b-4a80-446f-a004-aed3681e79d3

import Mathlib
import Definitions.hex_93.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumFrobeniusGcd
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumFrobeniusGcdStatement
import Theorems.hex_d1.hex_5d.Thm_GlobalTheory_LKRes_ResSplit_pow_pow_eq_of_zmod
import Theorems.hex_4f.hex_01.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrob_pow_apply
import Theorems.hex_3d.hex_c5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isFrob_frobK
import Theorems.hex_8c.hex_d9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_GK
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
namespace GlobalTheory.LKRes.ResSplit
theorem spread_main (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hK : FiniteDimensional ℚ_[p] K) (f r : ℕ) (hq : qK p K = p ^ f) (hr : 0 < r)
    (ζ : PadicAlgCl p) (hζ : ζ ^ (p ^ r - 1) = 1) (c : Fin r → K) (s : ℕ) :
    ∃ i < Nat.gcd f r, ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ s) ^ (j : ℕ)‖ =
      ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ i) ^ (j : ℕ)‖ := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set d := Nat.gcd f r with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right f hr
  refine ⟨s % d, Nat.mod_lt _ hd0, ?_⟩
  haveI : NeZero r := ⟨hr.ne'⟩

  set a : ℕ := ((f.gcdA r : ℤ) : ZMod r).val with ha
  have hfa : ((f : ZMod r) * (a : ZMod r)) = (d : ZMod r) := by
    rw [ha, ZMod.natCast_zmod_val]
    have h := Nat.gcd_eq_gcd_ab f r
    have h2 : ((d : ℤ) : ZMod r) = (((f : ℤ) * f.gcdA r + (r : ℤ) * f.gcdB r : ℤ) : ZMod r) := by
      rw [hd, h]
    push_cast at h2
    rw [ZMod.natCast_self, zero_mul, add_zero] at h2
    exact h2.symm
  set k := a * (s / d) with hk
  have hcong : ((s % d + f * k : ℕ) : ZMod r) = (s : ZMod r) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, hfa]
    conv_rhs => rw [← Nat.mod_add_div s d]
    push_cast
    ring

  have hpN : ¬ p ∣ p ^ r - 1 := by
    intro hdvd
    have h1 : p ∣ p ^ r := dvd_pow_self p hr.ne'
    have h2 : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
    have h3 : p ∣ p ^ r - (p ^ r - 1) := Nat.dvd_sub h1 hdvd
    rw [show p ^ r - (p ^ r - 1) = 1 by omega] at h3
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h3)
  set i := s % d
  have hζi : (ζ ^ p ^ i) ^ (p ^ r - 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hφ : (frobK p K ^ k) (ζ ^ p ^ i) = ζ ^ p ^ s := by
    rw [IsFrob.pow_apply hK (isFrob_frobK hK) hpN k hζi, hq, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_pow_eq_of_zmod hζ (by omega) hcong
  set φ := frobK p K ^ k
  have hsum : φ (∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ i) ^ (j : ℕ)) =
      ∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ s) ^ (j : ℕ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hφ]
    congr 1
    exact φ.commutes (c j)
  rw [← hsum, norm_GK]
end GlobalTheory.LKRes.ResSplit
end
section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
theorem GlobalTheory.LKRes.ResSplit.spread : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (f r : ℕ), qK p K = p ^ f → 0 < r → ∀ (ζ : PadicAlgCl p), ζ ^ (p ^ r - 1) = 1 → ∀ (c : Fin r → K) (s : ℕ), ∃ i < Nat.gcd f r, ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ s) ^ (j : ℕ)‖ = ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ i) ^ (j : ℕ)‖ :=
  fun p _ K hK f r hq hr ζ hζ c s => GlobalTheory.LKRes.ResSplit.spread_main p K hK f r hq hr ζ hζ c s
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (f r : ℕ), qK p K = p ^ f → 0 < r → ∀ (ζ : PadicAlgCl p), ζ ^ (p ^ r - 1) = 1 → ∀ (c : Fin r → K) (s : ℕ), ∃ i < Nat.gcd f r, ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ s) ^ (j : ℕ)‖ = ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ i) ^ (j : ℕ)‖ := by
  first | exact @GlobalTheory.LKRes.ResSplit.spread | exact GlobalTheory.LKRes.ResSplit.spread | (intros; apply GlobalTheory.LKRes.ResSplit.spread <;> assumption)
