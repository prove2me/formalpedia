-- Prove2me | solution 1 for TimePriorityAuction.sec5_ordering
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:12.247091+00:00
-- url     : https://prove2.me/submissions/bc30419c-d9a0-4196-90a3-671a79ce3b88

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff

set_option autoImplicit false

open TimePriorityAuction Set Filter Topology

private lemma change_sum {n : ℕ} (i : Fin n) (x k : ℝ) :
    (∑ j : Fin n, if j = i then x else k) = n * k + (x-k) := by
  have e (j : Fin n) : (if j = i then x else k) = k + (if j = i then x-k else 0) := by
    split <;> ring
  simp_rw [e]
  simp [Finset.sum_add_distrib]

set_option maxHeartbeats 1000000 in
theorem solution (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (hN : 3 ≤ nw + nl)
    (V C lam T : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam) (hT : 0 < T) (kl kw : ℝ)
    (hkl : 0 < kl) (hkw : 0 < kw) (hNE : IsTSNE nw nl V C lam T kl kw) :
    (0 < kl ∧ kl < kw) ∧
    (0 < mwLoserValue nw nl V C lam T kl kw ∧
      mwLoserValue nw nl V C lam T kl kw < mwWinnerValue nw nl V C lam T kl kw) := by
  let W := (nw : ℝ) * kw
  let L := (nl : ℝ) * kl
  let K := W + L
  let t := lam * T
  let E := Real.exp (-(t * W))
  have ht : 0 < t := by unfold t; positivity
  have hw : (1 : ℝ) ≤ nw := by exact_mod_cast hnw
  have hl : (1 : ℝ) ≤ nl := by exact_mod_cast hnl
  have hWw : kw ≤ W := le_mul_of_one_le_left hkw.le hw
  have hW := hkw.trans_le hWw
  have hL : 0 < L := hkl.trans_le (le_mul_of_one_le_left hkl.le hl)
  have hK : 0 < K := add_pos hW hL
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 0 < 1 - E := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht hW)))
  have lw : IsLocalMax (fun x => V * (x / (W + (x-kw)) *
      (1 - L / (W + (x-kw) + L) * Real.exp (-(t * (W + (x-kw)))))) - C*x) kw := by
    filter_upwards [Ici_mem_nhds hkw] with x hx
    have h := hNE.2 (Sum.inl ⟨0,hnw⟩) x hx
    simpa [mwPayoff, Function.update_apply, tsProfile, change_sum, W, L, t] using h
  have ll : IsLocalMax (fun x => V * (x / (W + (L + (x-kl))) * E) - C*x) kl := by
    filter_upwards [Ici_mem_nhds hkl] with x hx
    have h := hNE.2 (Sum.inr ⟨0,hnl⟩) x hx
    simpa [mwPayoff, Function.update_apply, tsProfile, change_sum, W, L, E, t] using h
  have lc : C = V * ((K-kl)/K^2 * E) := by
    have d := hasDerivAt_id' kl
    have h := ll.hasDerivAt_eq_zero ((((d.div (((d.sub_const kl).const_add L).const_add W)
      (by simpa [K] using hK.ne')).mul_const E).const_mul V).sub (d.const_mul C))
    simpa [K, sub_eq_zero] using (sub_eq_zero.mp h).symm
  have wc : C = V * ((W-kw)/W^2 * (1-E) + (K-kw)/K^2 * E +
      t * E * kw * L / (W*K)) := by
    have d := hasDerivAt_id' kw
    have dw := (d.sub_const kw).const_add W
    have h := lw.hasDerivAt_eq_zero ((((d.div dw (by simpa using hW.ne')).mul
      ((((hasDerivAt_const kw L).div (dw.add_const L) (by simpa [K] using hK.ne')).mul
        ((dw.const_mul t).neg.exp)).const_sub 1)).const_mul V).sub (d.const_mul C))
    simp only [Pi.div_apply, Pi.mul_apply, Pi.neg_apply, sub_self, add_zero, one_mul, mul_one,
      sub_eq_zero, zero_mul, zero_sub] at h
    rw [← h]
    change V * ((W-kw)/W^2 * (1-L/K*E) + kw/W * -(-L/K^2 * E + L/K * (E * -t))) = _
    have hLK : L = K - W := by unfold K; ring
    rw [hLK]
    field_simp
    ring
  have ord : kl < kw := by
    by_contra! bad
    have he := mul_left_cancel₀ hV.ne' (lc.symm.trans wc)
    have q := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_left bad K) (sq_nonneg K)) hE.le
    have p := mul_nonneg (div_nonneg (sub_nonneg.mpr hWw) (sq_nonneg W)) hE1.le
    have r : 0 < t * E * kw * L / (W*K) := by positivity
    linarith only [he,q,p,r]
  have pos : 0 < V * (kl / K * E) - C*kl := by
    rw [lc, show V * (kl / K * E) - V * ((K-kl)/K^2 * E) * kl = V * E * kl^2 / K^2 by
      field_simp; ring]
    positivity
  refine ⟨⟨hkl,ord⟩,pos,?_⟩
  change V * (kl / K * E) - C*kl < V * (kw/W * (1-L/K*E)) - C*kw
  rw [← sub_pos, lc]
  have e : V * (kw/W * (1-L/K*E)) - V * ((K-kl)/K^2 * E) * kw -
      (V * (kl / K * E) - V * ((K-kl)/K^2 * E) * kl) =
      V * (kw/W * (1-E) + E * kl * (kw-kl) / K^2) := by
    rw [show L = K-W by unfold K; ring]
    field_simp
    ring
  rw [e]
  have := sub_pos.mpr ord
  positivity
