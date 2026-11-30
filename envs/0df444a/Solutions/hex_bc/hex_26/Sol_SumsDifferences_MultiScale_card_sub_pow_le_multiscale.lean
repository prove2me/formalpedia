-- Prove2me | solution 1 for SumsDifferences.MultiScale.card_sub_pow_le_multiscale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:58.987629+00:00
-- url     : https://prove2.me/submissions/aa0f1a6f-96c1-4505-8efa-bd590e1877e6

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_08.hex_59.Thm_SumsDifferences_MultiScale_card_sub_pow_mul_le_telescope
public import Theorems.hex_51.hex_2c.Thm_SumsDifferences_ConverseAmplification_card_nsmul_sub_nsmul_le_real


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.MultiScale
theorem _root_.solution {A B : Finset G} {K lam C : ℝ} (hA : A.Nonempty)
    (hB : B.Nonempty) (hK : (#(A + B) : ℝ) ≤ K * #A) (hlam : 1 ≤ lam) (hC : 0 < C)
    (hpair : ∀ X ⊆ A, (#(X - B) : ℝ) ≤ C * (#(X + B) : ℝ) ^ lam) (J : ℕ) :
    (#(A - B) : ℝ) ^ J ≤
      (C ^ (1 / lam) * #(A + B)) ^ J * (K ^ (2 * 4 ^ J) * #A) ^ (1 + J * (1 - 1 / lam)) := by
  have hlam0 : 0 < lam := by linarith
  have ha : 0 ≤ 1 - 1 / lam := by rw [sub_nonneg, div_le_one hlam0]; exact hlam
  have ht := card_sub_pow_mul_le_telescope hB hlam hC hpair J
  have h1 : (1 : ℝ) ≤ #(1 • B - 1 • B) := by
    have : (1 • B - 1 • B).Nonempty := hB.nsmul.sub hB.nsmul
    exact_mod_cast this.card_pos
  have hM : (#((4 ^ J) • B - (4 ^ J) • B) : ℝ) ≤ K ^ (2 * 4 ^ J) * #A := by
    have := ConverseAmplification.card_nsmul_sub_nsmul_le_real hA hK (4 ^ J) (4 ^ J)
    rwa [show 4 ^ J + 4 ^ J = 2 * 4 ^ J by ring] at this
  have hexp : 0 ≤ 1 + (J : ℝ) * (1 - 1 / lam) := by positivity
  have hMa : (#((4 ^ J) • B - (4 ^ J) • B) : ℝ) ^ (1 + J * (1 - 1 / lam)) ≤
      (K ^ (2 * 4 ^ J) * #A) ^ (1 + J * (1 - 1 / lam)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hM hexp
  have hd0 : (0 : ℝ) ≤ (#(A - B) : ℝ) ^ J := by positivity
  calc (#(A - B) : ℝ) ^ J ≤ (#(A - B) : ℝ) ^ J * #(1 • B - 1 • B) := le_mul_of_one_le_right hd0 h1
    _ ≤ _ := ht
    _ ≤ _ := by gcongr
end SumsDifferences.MultiScale
