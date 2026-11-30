-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_slack_rescaling_squared_step_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:35:20.219151+00:00
-- url     : https://prove2.me/submissions/b25c8ec0-d169-4852-b244-b2f3a800128f

import Mathlib

open Finset

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) (α : I → ℝ) (r₀ : I) (ε Δmax R : ℝ) (hε : 0 < ε)
    (hΔmax : Δ r₀ ≤ Δmax) (hR : ‖v r₀‖ ≤ R) :
    let K : I → I → ℝ := fun r q =>
      inner ℝ (v r) (v q) + if own r = own q then (n : ℝ) / (C * (√(Δ r) * √(Δ q))) else 0
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, a r - 1 / 2 * ∑ r, ∑ q, a r * a q * K r q
    let w : E := ∑ r, α r • v r
    let ξ : Fin n → ℝ := fun i => ∑ r, if own r = i then (n : ℝ) * α r / (C * √(Δ r)) else 0
    ξ (own r₀) + ε < √(Δ r₀) * (1 - inner ℝ w (v r₀)) →
    ∃ β : ℝ, 0 ≤ β ∧
      ε ^ 2 / (2 * (Δmax * R ^ 2 + n / C)) ≤ Θ (fun q => α q + if q = r₀ then β else 0) - Θ α := by
  intro K Θ w ξ hstep
  have hK : ∀ r q, K r q = K q r := by
    intro r q; simp only [K]; rw [real_inner_comm]
    by_cases h : own r = own q
    · rw [if_pos h, if_pos h.symm, mul_comm (√(Δ r))]
    · rw [if_neg h, if_neg (Ne.symm h)]
  set s := √(Δ r₀) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 (hΔ r₀)
  have hss : s * s = Δ r₀ := Real.mul_self_sqrt (hΔ r₀).le
  -- the partial derivative
  set g := 1 - ∑ q, α q * K r₀ q with hg
  have hsumK : ∑ q, α q * K r₀ q = inner ℝ w (v r₀) + ξ (own r₀) / s := by
    simp only [K, mul_add, sum_add_distrib, w, ξ, sum_inner, inner_smul_left, conj_trivial,
      sum_div]
    congr 1
    · exact sum_congr rfl fun q _ => by rw [real_inner_comm]
    · refine sum_congr rfl fun q _ => ?_
      by_cases h : own r₀ = own q
      · rw [if_pos h, if_pos h.symm]
        have := Real.sqrt_pos.2 (hΔ q)
        rw [← hs]
        field_simp
      · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have hgpos : ε / s ≤ g := by
    rw [hg, hsumK, div_le_iff₀ hspos]
    have : (1 - (inner ℝ w (v r₀) + ξ (own r₀) / s)) * s = s * (1 - inner ℝ w (v r₀)) - ξ (own r₀) := by
      field_simp; ring
    rw [this]; linarith
  -- the diagonal entry
  set J := K r₀ r₀ with hJ
  have hJval : J = ‖v r₀‖ ^ 2 + n / (C * Δ r₀) := by
    simp only [hJ, K, if_true, real_inner_self_eq_norm_sq]; rw [← hs, hss]
  have hJpos : 0 < J := by
    rw [hJval]; have : 0 < (n : ℝ) / (C * Δ r₀) := div_pos (by exact_mod_cast hn) (mul_pos hC (hΔ r₀))
    positivity
  -- the gain along the coordinate direction
  have hgain : ∀ β, Θ (fun q => α q + if q = r₀ then β else 0) - Θ α = β * g - β ^ 2 / 2 * J := by
    intro β
    simp only [Θ]
    have e1 : ∑ r, (α r + if r = r₀ then β else 0) = ∑ r, α r + β := by
      rw [sum_add_distrib]; simp
    have e2 : ∑ r, ∑ q, (α r + if r = r₀ then β else 0) * (α q + if q = r₀ then β else 0) * K r q =
        ∑ r, ∑ q, α r * α q * K r q + β * ∑ q, α q * K r₀ q + β * ∑ r, α r * K r r₀ + β ^ 2 * J := by
      have : ∀ r q, (α r + if r = r₀ then β else 0) * (α q + if q = r₀ then β else 0) * K r q =
          α r * α q * K r q + (if r = r₀ then β * (α q * K r₀ q) else 0) +
          (if q = r₀ then β * (α r * K r r₀) else 0) +
          (if r = r₀ then (if q = r₀ then β ^ 2 * J else 0) else 0) := by
        intro r q
        by_cases hr : r = r₀ <;> by_cases hq : q = r₀ <;> simp [hr, hq, hJ] <;> ring
      simp_rw [this, sum_add_distrib]
      simp [mul_sum]
    rw [e1, e2]
    have e3 : ∑ r, α r * K r r₀ = ∑ q, α q * K r₀ q := sum_congr rfl fun r _ => by rw [hK]
    rw [e3, hg]; ring
  refine ⟨g / J, div_nonneg (le_trans (div_pos hε hspos).le hgpos) hJpos.le, ?_⟩
  rw [hgain]
  have hval : g / J * g - (g / J) ^ 2 / 2 * J = g ^ 2 / (2 * J) := by field_simp; ring
  rw [hval]
  -- g² ≥ ε²/Δ and Δ J ≤ Δmax R² + n/C
  have hg2 : ε ^ 2 / Δ r₀ ≤ g ^ 2 := by
    have h0 : 0 ≤ ε / s := (div_pos hε hspos).le
    have := pow_le_pow_left₀ h0 hgpos 2
    rwa [div_pow, sq s, hss] at this
  have hR2 : ‖v r₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  have hDJ : Δ r₀ * J ≤ Δmax * R ^ 2 + n / C := by
    rw [hJval, mul_add]
    have : Δ r₀ * (n / (C * Δ r₀)) = n / C := by field_simp [(hΔ r₀).ne']
    rw [this]
    have hR0 : 0 ≤ R ^ 2 := sq_nonneg R
    nlinarith [hΔ r₀]
  have hDJpos : 0 < Δ r₀ * J := mul_pos (hΔ r₀) hJpos
  calc ε ^ 2 / (2 * (Δmax * R ^ 2 + n / C)) ≤ ε ^ 2 / (2 * (Δ r₀ * J)) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    _ = ε ^ 2 / Δ r₀ / (2 * J) := by field_simp
    _ ≤ g ^ 2 / (2 * J) := by gcongr
