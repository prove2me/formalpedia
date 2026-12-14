-- Prove2me | solution 1 for ExpProductFormula.eq_88
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:58.966057+00:00
-- url     : https://prove2.me/submissions/ab82d142-8375-4fea-8701-c8b210d27b21

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace ExpProductFormula

private lemma exp_of_map_pow {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸] (f : 𝔸 →L[𝕜] 𝔸 →L[𝕜] 𝔸) (C : 𝔸)
    (hp : ∀ n : ℕ, f (C ^ n) = f C ^ n) :
    exp (f C) = f (exp C) := by
  rw [exp_eq_tsum 𝕜 (𝔸 := 𝔸 →L[𝕜] 𝔸), exp_eq_tsum 𝕜 (𝔸 := 𝔸),
    f.map_tsum (expSeries_summable' (𝕂 := 𝕜) C)]
  exact tsum_congr fun n => by rw [map_smul, hp]

theorem solution {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) (x : 𝕜) :
    exp (x • A) * B * exp (-(x • A)) = (exp (x • ad 𝕜 A)) B := by
  have hL (C : 𝔸) : exp (lmul 𝕜 C) = lmul 𝕜 (exp C) := by
    unfold lmul
    apply exp_of_map_pow
    intro n
    induction n with
    | zero => ext D; simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext D
      simp [mul_assoc]
  have hR (C : 𝔸) : exp (rmul 𝕜 C) = rmul 𝕜 (exp C) := by
    unfold rmul
    apply exp_of_map_pow
    intro n
    induction n with
    | zero => ext D; simp
    | succ n ih =>
      rw [pow_succ, pow_succ', ← ih]
      ext D
      simp [mul_assoc]
  have hsplit : x • ad 𝕜 A = rmul 𝕜 (-(x • A)) + lmul 𝕜 (x • A) := by
    rw [ad, smul_sub, sub_eq_add_neg, add_comm]
    simp only [lmul, rmul, map_neg, map_smul]
  have hc : Commute (rmul 𝕜 (-(x • A))) (lmul 𝕜 (x • A)) := by
    show _ * _ = _ * _
    ext D
    simp [lmul, rmul, mul_assoc]
  let _ : NormedAlgebra ℚ (𝔸 →L[𝕜] 𝔸) := .restrictScalars ℚ 𝕜 _
  rw [hsplit, exp_add_of_commute hc, hR, hL]
  rfl
