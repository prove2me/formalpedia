-- Prove2me | solution 1 for DerivativeChainShadow.forward_chain_half_angle_identity
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:41:13.566979+00:00
-- url     : https://prove2.me/submissions/0c6633c5-464b-4052-8d49-721298fc46f5

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_87.hex_1f.Thm_DerivativeChainShadow_forward_half_angle_identity
set_option autoImplicit false
namespace DerivativeChainShadow
end DerivativeChainShadow

section
set_option autoImplicit false
open scoped BigOperators

namespace DerivativeChainShadow

theorem edge_sum_endpoint {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ i : Fin n, (z i.succ - z i.castSucc)) = z (Fin.last n) - z 0 := by
  have h₀ := Fin.sum_univ_succ z
  have h₁ := Fin.sum_univ_castSucc z
  rw [Finset.sum_sub_distrib]
  linear_combination h₁ - h₀

theorem chainCost_edge_sum {n : ℕ} (z : Fin (n + 1) → ℂ) :
    DerivativeChainPrivate.chainCost z =
      ∑ i : Fin n, ‖z i.succ - z i.castSucc‖ := by
  simp only [DerivativeChainPrivate.chainCost]
  rfl

theorem forward_chain_half_angle_identity {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1)
    (hforward : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re) :
    (DerivativeChainPrivate.chainCost z)^2 =
      ‖z (Fin.last n) - z 0‖^2 + (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) *
        (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re) *
        ((e * (z i.succ - z i.castSucc)).im /
            (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) -
          (e * (z j.succ - z j.castSucc)).im /
            (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re))^2 := by
  let v : Fin n → ℂ := fun i => e * (z i.succ - z i.castSucc)
  have hc : (∑ i, ‖v i‖) = DerivativeChainPrivate.chainCost z := by
    rw [chainCost_edge_sum]
    simp [v, he]
  have hs : (∑ i, v i) = e * (z (Fin.last n) - z 0) := by
    simp only [v, ← Finset.mul_sum, edge_sum_endpoint]
  have hn : (∑ i, (v i).re)^2 + (∑ i, (v i).im)^2 =
      ‖z (Fin.last n) - z 0‖^2 := by
    have hh : (∑ i, (v i).re)^2 + (∑ i, (v i).im)^2 = ‖∑ i, v i‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.re_sum, Complex.im_sum, pow_two]
    rw [hh, hs, norm_mul, he, one_mul]
  have h := forward_half_angle_identity v hforward
  rw [hc, hn] at h
  simpa only [v, norm_mul, he, one_mul] using h

end DerivativeChainShadow

end

set_option autoImplicit false
open scoped BigOperators
open DerivativeChainShadow

theorem solution {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1)
    (hforward : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re) :
    (DerivativeChainPrivate.chainCost z)^2 =
      ‖z (Fin.last n) - z 0‖^2 + (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) *
        (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re) *
        ((e * (z i.succ - z i.castSucc)).im /
            (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) -
          (e * (z j.succ - z j.castSucc)).im /
            (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re))^2 := by
  exact DerivativeChainShadow.forward_chain_half_angle_identity z e he hforward
