-- Prove2me | solution 1 for Nikodym.LowerBound.carrier_step_arith
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:09:21.961136+00:00
-- url     : https://prove2.me/submissions/8de45249-6935-4928-8669-a77d43432970

import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
universe u
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution {L Ls ΔJ Δ T r q C k n : ℕ} (hΔJ : 0 < ΔJ)
    (h1 : Ls ^ n * q ≤ (C * ΔJ) ^ n * q ^ (k * n))
    (h2 : L * ΔJ ≤ Ls * (T * Δ))
    (h3 : T ≤ r * q)
    (h4 : r * L ≤ C * (Δ * q ^ (k + 1))) :
    L ^ (n * 2) * q ≤ (C * Δ) ^ (n * 2) * q ^ ((k + 1) * (n * 2)) := by
  -- multiply the selection inequality by the inductive hypothesis, then cancel `ΔJ ^ n`
  have key1 : ΔJ ^ n * (L ^ n * q) ≤ ΔJ ^ n * ((C * Δ) ^ n * T ^ n * q ^ (k * n)) :=
    calc ΔJ ^ n * (L ^ n * q) = (L * ΔJ) ^ n * q := by ring
      _ ≤ (Ls * (T * Δ)) ^ n * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 n)
      _ = (T * Δ) ^ n * (Ls ^ n * q) := by ring
      _ ≤ (T * Δ) ^ n * ((C * ΔJ) ^ n * q ^ (k * n)) := Nat.mul_le_mul_left _ h1
      _ = ΔJ ^ n * ((C * Δ) ^ n * T ^ n * q ^ (k * n)) := by ring
  have key2 : L ^ n * q ≤ (C * Δ) ^ n * T ^ n * q ^ (k * n) :=
    Nat.le_of_mul_le_mul_left key1 (pow_pos hΔJ n)
  -- replace `T` by `r q`
  have key3 : L ^ n * q ≤ (C * Δ) ^ n * r ^ n * q ^ ((k + 1) * n) :=
    calc L ^ n * q ≤ (C * Δ) ^ n * T ^ n * q ^ (k * n) := key2
      _ ≤ (C * Δ) ^ n * (r * q) ^ n * q ^ (k * n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 n))
      _ = (C * Δ) ^ n * r ^ n * q ^ ((k + 1) * n) := by ring
  -- multiply by `L ^ n` and use `r L ≤ C Δ q ^ (k + 1)`
  calc L ^ (n * 2) * q = L ^ n * (L ^ n * q) := by ring
    _ ≤ L ^ n * ((C * Δ) ^ n * r ^ n * q ^ ((k + 1) * n)) := Nat.mul_le_mul_left _ key3
    _ = (C * Δ) ^ n * (r * L) ^ n * q ^ ((k + 1) * n) := by ring
    _ ≤ (C * Δ) ^ n * (C * (Δ * q ^ (k + 1))) ^ n * q ^ ((k + 1) * n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 n))
    _ = (C * Δ) ^ (n * 2) * q ^ ((k + 1) * (n * 2)) := by ring
end Nikodym.LowerBound
