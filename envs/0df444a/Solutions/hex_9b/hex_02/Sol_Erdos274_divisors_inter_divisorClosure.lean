-- Prove2me | solution 1 for Erdos274.divisors_inter_divisorClosure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:53.21793+00:00
-- url     : https://prove2.me/submissions/c77c33cb-da52-4d13-b186-f00573bdfc3e

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.mass_empty
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_singleton

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {m : ℕ} (hm : m ≠ 0) {R : Finset ℕ}
    (hR : ∀ r ∈ R, r ≠ 0) :
    m.divisors ∩ divisorClosure R = divisorClosure (R.image (Nat.gcd m)) := by
  classical
  ext d
  simp only [Finset.mem_inter, divisorClosure, Finset.mem_biUnion,
    Finset.mem_image]
  constructor
  · rintro ⟨hdm, r, hr, hdr⟩
    refine ⟨Nat.gcd m r, ⟨r, hr, rfl⟩, Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hdm).1 (Nat.mem_divisors.mp hdr).1,
        Nat.gcd_ne_zero_left hm⟩⟩
  · rintro ⟨g, ⟨r, hr, rfl⟩, hdg⟩
    have hdvd := (Nat.mem_divisors.mp hdg).1
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd.trans (Nat.gcd_dvd_left m r), hm⟩,
      r, hr, Nat.mem_divisors.mpr ⟨hdvd.trans (Nat.gcd_dvd_right m r), hR r hr⟩⟩
end Erdos274
