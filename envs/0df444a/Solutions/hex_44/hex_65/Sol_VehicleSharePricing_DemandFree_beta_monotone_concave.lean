-- Prove2me | solution 1 for VehicleSharePricing.DemandFree.beta_monotone_concave
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:01.378712+00:00
-- url     : https://prove2.me/submissions/eb9ff970-3bc7-40e2-b320-0b667a75c773

import Mathlib
import Definitions.hex_7f.hex_cb.Def_VehicleSharePricing_DemandFree_Beta

open VehicleSharePricing.DemandFree

theorem solution (N : ℕ) (hN : 1 ≤ N) (Δ : ℝ) (hΔ : 0 < Δ) :
    Monotone (beta N Δ) ∧
      ∀ K : ℕ, 1 ≤ K → beta N Δ (K + 1) - beta N Δ K ≤ beta N Δ K - beta N Δ (K - 1) := by
  let x := beta N Δ
  let d (k : ℕ) := x (k + 1) - x k
  let D (k : ℕ) := (N : ℝ) + k + Δ * (1 - x k)
  have spec (k : ℕ) (hk : x k ≤ 1) :
      0 < D k ∧ D k * x (k + 1) = (k : ℝ) + 1 ∧ x (k + 1) ≤ 1 := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlow : (k : ℝ) + 1 ≤ D k := by
      dsimp [D]
      linarith only [hN', mul_nonneg hΔ.le (sub_nonneg.mpr hk)]
    have hp : 0 < D k := lt_of_lt_of_le (by positivity) hlow
    have hrec : x (k + 1) = ((k : ℝ) + 1) / D k := by
      dsimp [x, D]
      rw [beta, ← add_assoc (N : ℝ), add_sub_cancel_right]
    rw [hrec]
    exact ⟨hp, mul_div_cancel₀ _ hp.ne', (div_le_one hp).mpr hlow⟩
  -- The last inequality yields the next comparison once we know Δ * d k ≤ 1.
  let P (k : ℕ) : Prop :=
    0 ≤ x k ∧ x k ≤ 1 ∧ 0 ≤ d k ∧ Δ * d k ≤ 1 ∧
      1 - x k + Δ * x k * d k ≤ D k * d k
  have init : P 0 := by
    have hx : x 0 = 0 := by simp [x, beta]
    obtain ⟨hp, heq, _⟩ := spec 0 (by simp [hx])
    have hd : D 0 * d 0 = 1 := by simpa [d, hx] using heq
    have hd0 : 0 ≤ d 0 := nonneg_of_mul_nonneg_right (by rw [hd]; norm_num) hp
    have hD : Δ ≤ D 0 := by
      simp [D, hx]
    exact ⟨hx.ge, by simp [hx], hd0, (mul_le_mul_of_nonneg_right hD hd0).trans hd.le,
      by simp [hx, hd]⟩
  have step (k : ℕ) (hk : P k) : P (k + 1) ∧ d (k + 1) ≤ d k := by
    obtain ⟨hx, hx1, hd, hcap, hest⟩ := hk
    obtain ⟨_, heq, hy1⟩ := spec k hx1
    obtain ⟨hp, heq', _⟩ := spec (k + 1) hy1
    have hy : 0 ≤ x (k + 1) := hx.trans (sub_nonneg.mp hd)
    have hD : D (k + 1) = D k + 1 - Δ * d k := by
      dsimp [D, d]
      push_cast
      ring
    have hid : D (k + 1) * d (k + 1) = 1 - x (k + 1) + Δ * x (k + 1) * d k := by
      change D (k + 1) * (x (k + 1 + 1) - x (k + 1)) = _
      rw [mul_sub, heq', hD]
      push_cast
      linarith only [heq]
    have hm := mul_nonneg hΔ.le hy
    have hd' : 0 ≤ d (k + 1) := by
      apply nonneg_of_mul_nonneg_right _ hp
      rw [hid]
      exact add_nonneg (sub_nonneg.mpr hy1) (mul_nonneg hm hd)
    have hdec : d (k + 1) ≤ d k := by
      apply le_of_mul_le_mul_left _ hp
      have hdx : x (k + 1) = x k + d k := by dsimp [d]; ring
      rw [hid, hD, hdx]
      linarith only [hest, mul_nonneg hd (sub_nonneg.mpr hcap)]
    refine ⟨⟨hy, hy1, hd', (mul_le_mul_of_nonneg_left hdec hΔ.le).trans hcap, ?_⟩, hdec⟩
    rw [hid]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdec hm)
  have inv (k : ℕ) : P k := Nat.rec init (fun i hi => (step i hi).1) k
  refine ⟨monotone_nat_of_le_succ (fun k => sub_nonneg.mp (inv k).2.2.1), ?_⟩
  rintro (_ | k) hK
  · omega
  · exact (step k (inv k)).2
