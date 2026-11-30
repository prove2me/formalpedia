-- Prove2me | solution 1 for BN.sum_antitone_le_two_largest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:57:58.028761+00:00
-- url     : https://prove2.me/submissions/9f75af52-48e2-44fb-88b3-b3dc80d48231

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {m : ℕ} (hm : 2 ≤ m)
    (lam q : Fin m → ℝ) (hlam : Antitone lam)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hsum : ∑ i, q i = 2) :
    ∑ i, lam i * q i ≤ lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ := by
  set a : Fin m := ⟨0, by omega⟩
  set b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hdecomp :=
    (sum_add_sum_compl ({a, b} : Finset (Fin m)) (fun i ↦ lam i * q i)).symm
  rw [hdecomp, sum_pair hab]
  have hlamb (i : Fin m) (hi : i ∈ ({a, b} : Finset (Fin m))ᶜ) : lam i ≤ lam b := by
    have hib : i ≠ a ∧ i ≠ b := by
      simpa [mem_compl, mem_insert, mem_singleton] using hi
    have : b ≤ i := Fin.le_iff_val_le_val.mpr (by
      change 1 ≤ i.val
      have : i.val ≠ 0 ∧ i.val ≠ 1 :=
        ⟨fun h ↦ hib.1 (Fin.ext h), fun h ↦ hib.2 (Fin.ext h)⟩
      omega)
    exact hlam this
  have hrest :
      ∑ i ∈ ({a, b} : Finset (Fin m))ᶜ, lam i * q i ≤
        lam b * ∑ i ∈ ({a, b} : Finset (Fin m))ᶜ, q i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hlamb i hi) (hq0 i)
  have hsum_rest :
      ∑ i ∈ ({a, b} : Finset (Fin m))ᶜ, q i = 2 - q a - q b := by
    have := (sum_add_sum_compl ({a, b} : Finset (Fin m)) q).symm
    simp only [sum_pair hab] at this
    linarith [hsum, this]
  have hstep :
      lam a * q a + lam b * q b +
          lam b * ∑ i ∈ ({a, b} : Finset (Fin m))ᶜ, q i =
        2 * lam b + (lam a - lam b) * q a := by
    rw [hsum_rest]
    ring
  have hlamab : lam b ≤ lam a :=
    hlam (show a ≤ b from Fin.le_iff_val_le_val.mpr (by simp [a, b]))
  have hfinal :
      2 * lam b + (lam a - lam b) * q a ≤ lam a + lam b := by
    have := mul_le_mul_of_nonneg_left (hq1 a) (sub_nonneg.mpr hlamab)
    linarith
  linarith [hrest, hstep, hfinal]
end BN
