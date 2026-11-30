-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.dhpr_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:00:40.606768+00:00
-- url     : https://prove2.me/submissions/a577875e-ff71-455e-a44e-ecac8d6db4cf

import Definitions.hex_6a.hex_84.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrimeD
import Definitions.hex_76.hex_25.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Complex Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds Formalism.ZeroFreeDirichlet
open LSeries ArithmeticFunction DirichletCharacter
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions
theorem _root_.solution (k : ℕ) {CT CD CH C A ℓ lam η F E M v0 : ℝ}
    (hCT : 0 ≤ CT) (hCD : 0 ≤ CD) (hCH : 0 ≤ CH)
    (hC1 : 30 * CD ≤ C) (hC2 : 18 * CT + 9 ≤ C) (hC3 : 110 * CH ≤ C)
    (hM0 : 0 < M) (hℓ1 : 1 ≤ ℓ) (hv00 : 0 ≤ v0) (hv0ℓ : v0 ≤ 9 * ℓ) (hA0 : 0 ≤ A)
    (hA : A ≤ CD * ℓ ^ 2 * lam) (hlam : 0 < lam) (hη : 0 < η) (hF : 0 < F) (hE0 : 0 ≤ E)
    (hexp : E ≤ 1 / M ^ 2) :
    2 * CT * v0 ^ (k + 1) +
      (2 * A * (2 * Real.exp 2 * ((k : ℝ) + 2) * (((k : ℝ) + 1) * F) / η ^ (k + 2))
      + 2 * CH * M * (Real.exp 1 * (((k : ℝ) + 1) * F) / η ^ (k + 1) * (20 * E))) ≤
    (C * lam * ℓ ^ 2 * ((k : ℝ) + 2) ^ 2 / η ^ (k + 2) + (C * ℓ) ^ (k + 1) / F
      + C * ((k : ℝ) + 2) * ℓ ^ 2 / (M * η ^ (k + 1))) * F := by
  have hd9 := Real.exp_one_lt_d9
  have he1 : Real.exp 1 ≤ 2.72 := by norm_num at hd9 ⊢; linarith
  have he2 : Real.exp 2 ≤ 7.4 := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h]; nlinarith [Real.exp_pos 1]
  have hC9 : 9 ≤ C := by linarith
  have hk : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
  have hi : 2 * CT * v0 ^ (k + 1) ≤ (C * ℓ) ^ (k + 1) := by
    calc 2 * CT * v0 ^ (k + 1) ≤ 2 * CT * (9 * ℓ) ^ (k + 1) := by gcongr
      _ = (18 * CT) * 9 ^ k * ℓ ^ (k + 1) := by ring
      _ ≤ C * C ^ k * ℓ ^ (k + 1) := by gcongr; linarith
      _ = (C * ℓ) ^ (k + 1) := by ring
  have hii : 2 * A * (2 * Real.exp 2 * ((k : ℝ) + 2) * (((k : ℝ) + 1) * F) / η ^ (k + 2)) ≤
      C * lam * ℓ ^ 2 * ((k : ℝ) + 2) ^ 2 / η ^ (k + 2) * F := by
    calc 2 * A * (2 * Real.exp 2 * ((k : ℝ) + 2) * (((k : ℝ) + 1) * F) / η ^ (k + 2))
        = (4 * A * Real.exp 2 * ((k : ℝ) + 2) * ((k : ℝ) + 1)) * (F / η ^ (k + 2)) := by ring
      _ ≤ (4 * (CD * ℓ ^ 2 * lam) * 7.4 * ((k : ℝ) + 2) * ((k : ℝ) + 2)) * (F / η ^ (k + 2)) := by
          gcongr
      _ = (29.6 * CD) * lam * ℓ ^ 2 * ((k : ℝ) + 2) ^ 2 * (F / η ^ (k + 2)) := by ring
      _ ≤ C * lam * ℓ ^ 2 * ((k : ℝ) + 2) ^ 2 * (F / η ^ (k + 2)) := by gcongr; linarith
      _ = _ := by ring
  have hiii : 2 * CH * M * (Real.exp 1 * (((k : ℝ) + 1) * F) / η ^ (k + 1) * (20 * E)) ≤
      C * ((k : ℝ) + 2) * ℓ ^ 2 / (M * η ^ (k + 1)) * F := by
    have hME : M * E ≤ 1 / M := by
      calc M * E ≤ M * (1 / M ^ 2) := by gcongr
        _ = 1 / M := by field_simp
    have hℓ2 : 1 ≤ ℓ ^ 2 := by nlinarith
    have hC' : 108.8 * CH ≤ C * ℓ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hℓ2 (by linarith : (0 : ℝ) ≤ C)]
    calc 2 * CH * M * (Real.exp 1 * (((k : ℝ) + 1) * F) / η ^ (k + 1) * (20 * E))
        = (40 * CH * Real.exp 1 * ((k : ℝ) + 1)) * (M * E) * (F / η ^ (k + 1)) := by ring
      _ ≤ (40 * CH * 2.72 * ((k : ℝ) + 2)) * (1 / M) * (F / η ^ (k + 1)) := by gcongr
      _ = (108.8 * CH) * ((k : ℝ) + 2) * (F / (M * η ^ (k + 1))) := by field_simp; ring
      _ ≤ (C * ℓ ^ 2) * ((k : ℝ) + 2) * (F / (M * η ^ (k + 1))) := by gcongr
      _ = _ := by ring
  have hexpand : (C * lam * ℓ ^ 2 * ((k : ℝ) + 2) ^ 2 / η ^ (k + 2) + (C * ℓ) ^ (k + 1) / F
      + C * ((k : ℝ) + 2) * ℓ ^ 2 / (M * η ^ (k + 1))) * F =
      C * lam * ℓ ^ 2 * ((k : ℝ) + 2) ^ 2 / η ^ (k + 2) * F + (C * ℓ) ^ (k + 1)
      + C * ((k : ℝ) + 2) * ℓ ^ 2 / (M * η ^ (k + 1)) * F := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hF.ne']
  rw [hexpand]
  linarith
end Formalism.HermitianLattices.Ext.PrimesInProgressions
