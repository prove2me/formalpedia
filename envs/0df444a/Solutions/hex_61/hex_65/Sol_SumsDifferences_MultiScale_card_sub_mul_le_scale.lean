-- Prove2me | solution 1 for SumsDifferences.MultiScale.card_sub_mul_le_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:34:31.428054+00:00
-- url     : https://prove2.me/submissions/770c4983-e04b-40e0-9818-d8c768d2c11b

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_f2.hex_b5.Thm_SumsDifferences_MultiScale_card_nsmul_sub_nsmul_mono
public import Theorems.hex_c2.hex_ce.Thm_SumsDifferences_MultiScale_sub_sub_eq
public import Theorems.hex_04.hex_dc.Thm_SumsDifferences_MultiScale_sub_add_sub_eq
public import Theorems.hex_be.hex_72.Thm_SumsDifferences_ConverseAmplification_card_sub_mul_card_le_localized_const


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.MultiScale
theorem _root_.solution {A B : Finset G} (hB : B.Nonempty) {lam C : ℝ} (hlam : 1 ≤ lam)
    (hC : 0 < C) (hpair : ∀ X ⊆ A, (#(X - B) : ℝ) ≤ C * (#(X + B) : ℝ) ^ lam) {h : ℕ}
    (hh : 1 ≤ h) :
    (#(A - B) : ℝ) * #(h • B - h • B) ≤
      C ^ (1 / lam) * (#((4 * h) • B - (4 * h) • B) : ℝ) ^ (2 - 1 / lam) * #(A + B) := by
  have hD : (h • B - h • B).Nonempty := hB.nsmul.sub hB.nsmul
  have hloc := ConverseAmplification.card_sub_mul_card_le_localized_const A B (h • B - h • B) hD
    hlam hC (fun X hX _ _ => hpair X hX)
  rw [sub_sub_eq, sub_add_sub_eq] at hloc
  have hU : (#((2 * h) • B - (2 * h + 1) • B) : ℝ) ≤ #((4 * h) • B - (4 * h) • B) := by
    exact_mod_cast card_nsmul_sub_nsmul_mono hB (by omega) (by omega)
  have hW : (#((3 * h) • B - (3 * h + 1) • B) : ℝ) ≤ #((4 * h) • B - (4 * h) • B) := by
    exact_mod_cast card_nsmul_sub_nsmul_mono hB (by omega) (by omega)
  have hMpos : (0 : ℝ) < #((4 * h) • B - (4 * h) • B) := by
    have : ((4 * h) • B - (4 * h) • B).Nonempty := hB.nsmul.sub hB.nsmul
    exact_mod_cast this.card_pos
  set M : ℝ := (#((4 * h) • B - (4 * h) • B) : ℝ)
  have hlam0 : 0 < lam := by linarith
  have ha : 0 ≤ 1 - 1 / lam := by rw [sub_nonneg, div_le_one hlam0]; exact hlam
  have hM0 : 0 ≤ M := by positivity
  have hUa : (#((2 * h) • B - (2 * h + 1) • B) : ℝ) ^ (1 - 1 / lam) ≤ M ^ (1 - 1 / lam) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hU ha
  have hsplit : M ^ (2 - 1 / lam) = M ^ (1 - 1 / lam) * M := by
    rw [show (2 : ℝ) - 1 / lam = (1 - 1 / lam) + 1 by ring, Real.rpow_add hMpos, Real.rpow_one]
  calc (#(A - B) : ℝ) * #(h • B - h • B)
      ≤ C ^ (1 / lam) * ((#((2 * h) • B - (2 * h + 1) • B) : ℝ) ^ (1 - 1 / lam) * #(A + B) *
          #((3 * h) • B - (3 * h + 1) • B)) := hloc
    _ ≤ C ^ (1 / lam) * (M ^ (1 - 1 / lam) * #(A + B) * M) := by gcongr
    _ = C ^ (1 / lam) * M ^ (2 - 1 / lam) * #(A + B) := by rw [hsplit]; ring
end SumsDifferences.MultiScale
