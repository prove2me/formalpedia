-- Prove2me | solution 1 for RiskBalancingMNL.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:18:15.606635+00:00
-- url     : https://prove2.me/submissions/aabae127-e87e-4438-85d2-2dc715ab12e0

import Mathlib
import Definitions.hex_56.hex_20.Def_RiskBalancingMNL_Supplement_AsymParams

open RiskBalancingMNL
open RiskBalancingMNL.Supplement

/-- **Theorem 2 (Optimal Markups in Risk-balancing Solution)**, Li & Webster, *Optimizing
Risk-balancing Return under Discrete Choice Models*, SSRN 3959428 (PDF of 2021-11-14), p.15: the
optimal markups are `mⱼ = 1/b̂ⱼ + π/λ − √((1/b̂ⱼ)² + θ)` for all `j` (19).

Stated for `λ ∈ (0, 1)` and every optimal markup vector `m` of problem (6) that satisfies
Assumption 1 (p.15), with `π` and `θ` evaluated at `m`.

**Formalization Note** Assumption 1, `λ ≤ π*/m*_max`, is encoded as `λ mᵢ ≤ π` for every `i`;
the two agree when `m*_max > 0`, and at `m = 0` (where the printed quotient is undefined) the
encoding holds trivially. -/
theorem solution {n : ℕ} (P : AsymParams n) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (m : Fin n → ℝ) (hm : P.IsOptimal lam m) (hA1 : ∀ i, lam * m i ≤ P.profit m) :
    ∀ j, m j = 1 / P.bHat j + P.profit m / lam - Real.sqrt ((1 / P.bHat j) ^ 2 + P.theta lam m) := by
      obtain ⟨hfeas, hopt⟩ := hm
      have hw : ∀ i, 0 < P.attraction m i := fun i => Real.exp_pos _
      have hD : 0 < ∑ i, P.attraction m i + 1 := by
        have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hw i).le); linarith
      have hq : ∀ i, P.share m i = P.attraction m i / (∑ k, P.attraction m k + 1) := fun i => rfl
      have hqpos : ∀ i, 0 < P.share m i := fun i => by rw [hq]; exact div_pos (hw i) hD
      have hq0 : P.noPurchase m = 1 / (∑ k, P.attraction m k + 1) := by
        unfold AsymParams.noPurchase; ring_nf
      have hq0pos : 0 < P.noPurchase m := by rw [hq0]; positivity
      have hsumq : ∑ i, P.share m i + P.noPurchase m = 1 := by
        simp only [hq, hq0, ← Finset.sum_div]; field_simp
      have FOC : ∀ i, 2 * P.profit m * (1 - P.bHat i * m i + P.bHat i * P.profit m)
          - lam * (2 * m i - P.bHat i * m i ^ 2 + P.bHat i * P.spread m) = 0 := by
        rcases hfeas.lt_or_eq with hpos | hzero
        · intro i
          set δ : Fin n → ℝ := fun k => if k = i then 1 else 0 with hδ
          set mt : ℝ → Fin n → ℝ := fun t k => m k + t * δ k with hmt
          have hmt0 : mt 0 = m := by funext k; simp [hmt]
          set w : ℝ → Fin n → ℝ := fun t k => P.attraction (mt t) k with hwdef
          have hwd : ∀ k, HasDerivAt (fun t => w t k) (w 0 k * (-(P.bHat k * δ k))) 0 := by
            intro k
            have h1 := ((((hasDerivAt_id (0:ℝ)).mul_const (δ k)).const_add (m k)).const_mul
              (P.bHat k)).const_sub (P.aHat k - P.bHat k * P.c k)
            have h2 := h1.exp
            convert h2 using 1
            · simp [hwdef, AsymParams.attraction, hmt]
            · simp only [hwdef, hmt0]; simp [AsymParams.attraction]
          have hND : HasDerivAt (fun t => ∑ k, (m k + t * δ k) * w t k)
              (∑ k, (δ k * w 0 k + m k * (w 0 k * -(P.bHat k * δ k)))) 0 := by
            have := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
              (((hasDerivAt_id' (x := (0:ℝ))).mul_const (δ k)).const_add (m k)).mul (hwd k))
            exact this.congr_deriv (by simp)
          have hDD : HasDerivAt (fun t => ∑ k, w t k + 1) (∑ k, w 0 k * -(P.bHat k * δ k)) 0 :=
            (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hwd k)).add_const 1
          have hGD : HasDerivAt (fun t => ∑ k, (m k + t * δ k) * ((m k + t * δ k) * w t k))
              (∑ k, (δ k * (m k * w 0 k) + m k * (δ k * w 0 k + m k * (w 0 k * -(P.bHat k * δ k))))) 0 := by
            have := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
              (((hasDerivAt_id' (x := (0:ℝ))).mul_const (δ k)).const_add (m k)).mul
              ((((hasDerivAt_id' (x := (0:ℝ))).mul_const (δ k)).const_add (m k)).mul (hwd k)))
            exact this.congr_deriv (by simp)
          have hprof : ∀ t, P.profit (mt t) = (∑ k, (m k + t * δ k) * w t k) / (∑ k, w t k + 1) := by
            intro t
            unfold AsymParams.profit AsymParams.share FlagshipMEA.Monopoly.logitShare
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _
            simp [hwdef, hmt, mul_div_assoc]
          have hspr : ∀ t, P.spread (mt t)
              = (∑ k, (m k + t * δ k) * ((m k + t * δ k) * w t k)) / (∑ k, w t k + 1) := by
            intro t
            unfold AsymParams.spread AsymParams.share FlagshipMEA.Monopoly.logitShare
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _
            simp only [hwdef, hmt]; ring
          have hD0 : (∑ k, w 0 k + 1) ≠ 0 := by
            simp only [hwdef, hmt0]; exact hD.ne'
          have hPD := hND.fun_div hDD hD0
          have hSD := hGD.fun_div hDD hD0
          have hphi := (hPD.pow 2).sub (hSD.const_mul lam)
          have hmax : IsLocalMax (fun t => ((∑ k, (m k + t * δ k) * w t k) / (∑ k, w t k + 1)) ^ 2
              - lam * ((∑ k, (m k + t * δ k) * ((m k + t * δ k) * w t k)) / (∑ k, w t k + 1))) 0 := by
            have hc : ContinuousAt (fun t => (∑ k, (m k + t * δ k) * w t k) / (∑ k, w t k + 1)) 0 :=
              hPD.continuousAt
            have hp0 : 0 < (∑ k, (m k + 0 * δ k) * w 0 k) / (∑ k, w 0 k + 1) := by
              rw [← hprof, hmt0]; exact hpos
            filter_upwards [hc.eventually (lt_mem_nhds hp0)] with t ht
            rw [← hprof, ← hspr, ← hprof, ← hspr, hmt0]
            rw [← hprof] at ht
            exact hopt _ ht.le
          have h0 := hmax.hasDerivAt_eq_zero hphi
          have hs1 : ∑ k, (δ k * w 0 k + m k * (w 0 k * -(P.bHat k * δ k)))
              = w 0 i * (1 - P.bHat i * m i) := by
            rw [Finset.sum_eq_single i]
            · simp [hδ]; ring
            · intro k _ hk; simp [hδ, hk]
            · simp
          have hs2 : ∑ k, w 0 k * -(P.bHat k * δ k) = -(P.bHat i * w 0 i) := by
            rw [Finset.sum_eq_single i]
            · simp [hδ]; ring
            · intro k _ hk; simp [hδ, hk]
            · simp
          have hs3 : ∑ k, (δ k * (m k * w 0 k) + m k * (δ k * w 0 k + m k * (w 0 k * -(P.bHat k * δ k))))
              = w 0 i * (2 * m i - P.bHat i * m i ^ 2) := by
            rw [Finset.sum_eq_single i]
            · simp [hδ]; ring
            · intro k _ hk; simp [hδ, hk]
            · simp
          have hD0' : 0 < ∑ k, w 0 k + 1 := by simp only [hwdef, hmt0]; exact hD
          have hs4 : ∑ k, (m k + 0 * δ k) * w 0 k = P.profit m * (∑ k, w 0 k + 1) := by
            have := hprof 0
            rw [hmt0] at this
            rw [this]; field_simp
          have hs5 : ∑ k, (m k + 0 * δ k) * ((m k + 0 * δ k) * w 0 k)
              = P.spread m * (∑ k, w 0 k + 1) := by
            have := hspr 0
            rw [hmt0] at this
            rw [this]; field_simp
          have hwi : 0 < w 0 i := by simp only [hwdef, hmt0]; exact hw i
          rw [hs1, hs2, hs3, hs4, hs5] at h0
          have key : w 0 i / (∑ k, w 0 k + 1) * (2 * P.profit m * (1 - P.bHat i * m i + P.bHat i * P.profit m)
              - lam * (2 * m i - P.bHat i * m i ^ 2 + P.bHat i * P.spread m)) = 0 := by
            refine Eq.trans ?_ h0
            field_simp; push_cast; ring
          rcases mul_eq_zero.1 key with h | h
          · exact absurd h (div_pos hwi hD0').ne'
          · exact h
        · have hm0 : ∀ i, m i = 0 := by
            have hle : ∀ i, m i ≤ 0 := fun i => by
              have := hA1 i; rw [← hzero] at this
              by_contra h; push_neg at h; nlinarith
            have hsum : ∑ i, m i * P.share m i = 0 := hzero.symm
            rw [Finset.sum_eq_zero_iff_of_nonpos] at hsum
            · intro i
              have := hsum i (Finset.mem_univ _)
              rcases mul_eq_zero.1 this with h | h
              · exact h
              · exact absurd h (hqpos i).ne'
            · intro i _; exact mul_nonpos_of_nonpos_of_nonneg (hle i) (hqpos i).le
          have hg : P.spread m = 0 := by
            unfold AsymParams.spread; simp [hm0]
          intro i; rw [← hzero, hg, hm0 i]; ring
      have hprofdef : P.profit m = ∑ i, m i * P.share m i := rfl
      have hspdef : P.spread m = ∑ i, m i ^ 2 * P.share m i := rfl
      have hterm : ∀ i, (m i - P.profit m / lam) * P.share m i / (P.bHat i * P.noPurchase m)
          = (lam / (2 * lam * P.noPurchase m)) * (m i ^ 2 * P.share m i)
            + (-(2 * P.profit m) / (2 * lam * P.noPurchase m)) * (m i * P.share m i)
            + ((2 * P.profit m ^ 2 - lam * P.spread m) / (2 * lam * P.noPurchase m)) * P.share m i := by
        intro i
        have hb := P.hb i
        have := FOC i
        field_simp
        linear_combination (-(P.share m i)) * this
      have htheta : P.theta lam m = (P.profit m / lam) ^ 2 - 2 * P.profit m ^ 2 / lam + P.spread m := by
        unfold AsymParams.theta
        rw [Finset.sum_congr rfl (fun i _ => hterm i)]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [← hprofdef, ← hspdef]
        have : ∑ i, P.share m i = 1 - P.noPurchase m := by linarith
        rw [this]
        field_simp
        ring
      intro j
      have hb := P.hb j
      have hnn : 0 ≤ 1 / P.bHat j + P.profit m / lam - m j := by
        have := hA1 j
        have h1 : m j ≤ P.profit m / lam := by rw [le_div_iff₀ hlam0]; linarith
        have h2 : 0 < 1 / P.bHat j := by positivity
        linarith
      have hsq : (1 / P.bHat j) ^ 2 + P.theta lam m = (1 / P.bHat j + P.profit m / lam - m j) ^ 2 := by
        rw [htheta]
        have := FOC j
        field_simp
        linear_combination (-(P.bHat j * lam)) * this
      rw [hsq, Real.sqrt_sq hnn]
      ring
