-- Prove2me | solution 1 for BoundInfo.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T23:59:56.192221+00:00
-- url     : https://prove2.me/submissions/e27a8996-3ec6-4728-b10c-4125f60717ea

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false
open Classical
set_option autoImplicit false

open Classical
namespace BoundInfo

theorem b2_none {U L : Type*} [Fintype L] (p : U × L → ℝ) (ε : ℝ) (u : U) :
    pushChannel p (bec ε) (u, none) = ε * ∑ l, p (u, l) := by
  simp only [pushChannel, bec, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem b2_some {U L : Type*} [Fintype L] (p : U × L → ℝ) (ε : ℝ) (u : U) (l : L) :
    pushChannel p (bec ε) (u, some l) = (1 - ε) * p (u, l) := by
  simp only [pushChannel, bec]
  rw [Finset.sum_eq_single l]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem b2_main {U L : Type*} [Fintype U] [Fintype L] (p : U × L → ℝ) (hp : IsLaw p)
    (ε : ℝ) :
    mutualInfo (pushChannel p (bec ε)) = (1 - ε) * mutualInfo p := by
  have hsum : ∑ u, ∑ l, p (u, l) = 1 := by rw [← Fintype.sum_prod_type]; exact hp.2
  have hsum' : ∑ l, ∑ u, p (u, l) = 1 := by rw [Finset.sum_comm]; exact hsum
  unfold mutualInfo entropy
  simp only [Fintype.sum_prod_type, Fintype.sum_option, b2_none, b2_some]
  simp only [Real.negMulLog_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.sum_div]
  simp only [hsum, hsum', Real.negMulLog_one]
  field_simp
  have h1 : ε + (1 - ε) = 1 := by ring
  simp only [h1, mul_one]
  ring

end BoundInfo

theorem solution {U L : Type*} [Fintype U] [Fintype L] (p : U × L → ℝ) (hp : BoundInfo.IsLaw p)
    (ε : ℝ) (_hε₀ : 0 ≤ ε) (_hε₁ : ε ≤ 1) :
    BoundInfo.mutualInfo (BoundInfo.pushChannel p (BoundInfo.bec ε)) =
      (1 - ε) * BoundInfo.mutualInfo p :=
  BoundInfo.b2_main p hp ε
