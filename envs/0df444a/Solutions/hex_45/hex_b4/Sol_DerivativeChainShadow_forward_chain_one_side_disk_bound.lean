-- Prove2me | solution 1 for DerivativeChainShadow.forward_chain_one_side_disk_bound
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:43:34.436518+00:00
-- url     : https://prove2.me/submissions/c1b8acdc-2e08-44c0-8ccc-48947468565c

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_5a.hex_0f.Thm_DerivativeChainShadow_forward_half_slope_interval_length
set_option autoImplicit false
namespace DerivativeChainShadow
end DerivativeChainShadow

section
set_option autoImplicit false
open scoped BigOperators

namespace DerivativeChainShadow

theorem forward_half_slope_abs_le_one (v : ℂ)
    (hforward : 0 ≤ v.re) : |v.im / (‖v‖ + v.re)| ≤ 1 := by
  by_cases hne : v = 0
  · simp [hne]
  have hw : 0 < ‖v‖ + v.re :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hne) hforward
  rw [abs_div, abs_of_pos hw]
  exact (div_le_one hw).mpr ((Complex.abs_im_le_norm v).trans
    (le_add_of_nonneg_right hforward))

end DerivativeChainShadow

end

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

end DerivativeChainShadow

end

section
set_option autoImplicit false
open scoped BigOperators

namespace DerivativeChainShadow

theorem forward_one_side_length {n : ℕ} (v : Fin n → ℂ)
    (hf : ∀ i, 0 ≤ (v i).re)
    (hside : (∀ i, 0 ≤ (v i).im) ∨ (∀ i, (v i).im ≤ 0)) :
    (∑ i, ‖v i‖) ≤ (5 / 3 : ℝ) * ‖∑ i, v i‖ := by
  rcases hside with hp | hn
  · have ha (i : Fin n) : 0 ≤ (v i).im / (‖v i‖ + (v i).re) :=
      div_nonneg (hp i) (add_nonneg (norm_nonneg _) (hf i))
    have hb (i : Fin n) : (v i).im / (‖v i‖ + (v i).re) ≤ 1 :=
      (abs_le.mp (forward_half_slope_abs_le_one (v i) (hf i))).2
    have h := forward_half_slope_interval_length v 0 1 hf
      (fun i _ => ha i) (fun i _ => hb i) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have ha (i : Fin n) : -1 ≤ (v i).im / (‖v i‖ + (v i).re) :=
      (abs_le.mp (forward_half_slope_abs_le_one (v i) (hf i))).1
    have hb (i : Fin n) : (v i).im / (‖v i‖ + (v i).re) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hn i) (add_nonneg (norm_nonneg _) (hf i))
    have h := forward_half_slope_interval_length v (-1) 0 hf
      (fun i _ => ha i) (fun i _ => hb i) (by norm_num) (by norm_num)
    norm_num at h
    exact h

theorem forward_chain_one_side_length {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (hside : (∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).im) ∨
      (∀ i : Fin n, (e * (z i.succ - z i.castSucc)).im ≤ 0)) :
    DerivativeChainPrivate.chainCost z ≤ (5 / 3 : ℝ) * ‖z (Fin.last n) - z 0‖ := by
  let v : Fin n → ℂ := fun i => e * (z i.succ - z i.castSucc)
  have h := forward_one_side_length v hf hside
  have hc : (∑ i, ‖v i‖) = DerivativeChainPrivate.chainCost z := by
    rw [chainCost_edge_sum]
    simp [v, he]
  have hs : (∑ i, v i) = e * (z (Fin.last n) - z 0) := by
    simp only [v, ← Finset.mul_sum, edge_sum_endpoint]
  simpa only [hc, hs, norm_mul, he, one_mul] using h

theorem forward_chain_one_side_disk_bound {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1) (o : ℂ) (R : ℝ)
    (hdisk : ∀ i, ‖z i - o‖ ≤ R)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (hside : (∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).im) ∨
      (∀ i : Fin n, (e * (z i.succ - z i.castSucc)).im ≤ 0)) :
    DerivativeChainPrivate.chainCost z ≤ (10 / 3 : ℝ) * R := by
  have h := forward_chain_one_side_length z e he hf hside
  have hd : ‖z (Fin.last n) - z 0‖ ≤ 2 * R := by
    calc
      _ = ‖(z (Fin.last n) - o) - (z 0 - o)‖ := by congr 1; ring
      _ ≤ ‖z (Fin.last n) - o‖ + ‖z 0 - o‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hdisk (Fin.last n), hdisk 0]
  linarith

end DerivativeChainShadow

end

set_option autoImplicit false
open scoped BigOperators
open DerivativeChainShadow

theorem solution {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1) (o : ℂ) (R : ℝ)
    (hdisk : ∀ i, ‖z i - o‖ ≤ R)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (hside : (∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).im) ∨
      (∀ i : Fin n, (e * (z i.succ - z i.castSucc)).im ≤ 0)) :
    DerivativeChainPrivate.chainCost z ≤ (10 / 3 : ℝ) * R := by
  exact DerivativeChainShadow.forward_chain_one_side_disk_bound z e he o R hdisk hf hside
