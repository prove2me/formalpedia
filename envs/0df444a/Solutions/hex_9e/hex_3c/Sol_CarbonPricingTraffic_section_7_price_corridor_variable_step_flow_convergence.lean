-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_variable_step_flow_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:58:26.428487+00:00
-- url     : https://prove2.me/submissions/62d65ca1-9899-492f-9752-2ca139b15ea0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_10.hex_69.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_variable_step
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

/-- If `a_k ≥ 0` changes by at most `K α_k` per step, the weighted sums `Σ α_k a_k` are bounded,
and `a_k` is infinitely often below every positive level, then `a_k → 0`. -/
theorem MCross.tendsto_zero (a α : ℕ → ℝ) (K S : ℝ) (ha : ∀ k, 0 ≤ a k) (hα : ∀ k, 0 ≤ α k)
    (hK : 0 < K) (hstep : ∀ k, |a (k + 1) - a k| ≤ K * α k)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, α k * a k ≤ S)
    (hinf : ∀ ε > 0, ∀ n₀ : ℕ, ∃ k ≥ n₀, a k < ε) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hnn : ∀ k, 0 ≤ α k * a k := fun k => mul_nonneg (hα k) (ha k)
  have hsm : Summable (fun k => α k * a k) := summable_of_sum_range_le hnn hsum
  have hT := hsm.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  -- choose N such that partial sums after N vary by less than δ
  set δ := ε * ε / (4 * K) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hT) (δ / 2) (by linarith)
  obtain ⟨k0, hk0N, hk0⟩ := hcon N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha k0)] at hk0
  have hex : ∃ k, k0 ≤ k ∧ a k < ε / 2 := by
    obtain ⟨k, hk, hlt⟩ := hinf (ε / 2) (by linarith) k0
    exact ⟨k, hk, hlt⟩
  classical
  set k1 := Nat.find hex with hk1def
  have hk1 : k0 ≤ k1 ∧ a k1 < ε / 2 := Nat.find_spec hex
  have hmin : ∀ k, k0 ≤ k → k < k1 → ε / 2 ≤ a k := by
    intro k hk hlt
    have := Nat.find_min hex hlt
    push Not at this
    exact this hk
  have hk01 : k0 < k1 := by
    rcases lt_or_eq_of_le hk1.1 with h | h
    · exact h
    · exfalso; rw [← h] at hk1; linarith [hk1.2]
  -- telescoping: a k0 - a k1 ≤ K Σ_{[k0,k1)} α
  have htel : ∀ m, a k0 - a (k0 + m) ≤ K * ∑ k ∈ Finset.Ico k0 (k0 + m), α k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add]
      have := hstep (k0 + m)
      have := neg_abs_le (a (k0 + m + 1) - a (k0 + m))
      linarith
  obtain ⟨m, hm⟩ : ∃ m, k1 = k0 + m := ⟨k1 - k0, by omega⟩
  have h1 := htel m
  rw [← hm] at h1
  have hsumα : ε / 2 < K * ∑ k ∈ Finset.Ico k0 k1, α k := by linarith [hk1.2]
  -- weighted sum over the crossing is large
  have hw : ε / 2 * ∑ k ∈ Finset.Ico k0 k1, α k ≤ ∑ k ∈ Finset.Ico k0 k1, α k * a k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have := hmin k hk.1 hk.2
    nlinarith [hα k]
  have hbig : δ < ∑ k ∈ Finset.Ico k0 k1, α k * a k := by
    have : ε / 2 * (ε / (2 * K)) < ε / 2 * ∑ k ∈ Finset.Ico k0 k1, α k := by
      apply mul_lt_mul_of_pos_left _ (by linarith)
      rw [div_lt_iff₀ (by linarith)]; linarith
    have e : δ = ε / 2 * (ε / (2 * K)) := by rw [hδ]; field_simp; ring
    linarith
  -- but the partial sums are Cauchy
  have hd0 := hN k0 hk0N
  have hd1 := hN k1 (hk0N.trans hk1.1)
  rw [Real.dist_eq] at hd0 hd1
  have hsplit : ∑ k ∈ Finset.range k1, α k * a k =
      ∑ k ∈ Finset.range k0, α k * a k + ∑ k ∈ Finset.Ico k0 k1, α k * a k :=
    (Finset.sum_range_add_sum_Ico _ hk1.1).symm
  have := abs_sub_lt_iff.mp hd0
  have := abs_sub_lt_iff.mp hd1
  linarith

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (hdiv : ¬ Summable α) :
    Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) := by
  obtain ⟨step, hsumb, hliminf⟩ := section_7_price_corridor_trial_and_error_variable_step N τ μ hμ
    hsm g B α hα hαC xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0 hstep
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  set C0 := ∑ j, ∑ ip, g j ip ^ 2 with hC0
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC00 : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have hbox : ∀ k j, lo j ≤ lam (k + 1) j ∧ lam (k + 1) j ≤ hi j := by
    intro k j
    rw [hstep k j]
    exact ⟨le_min ((hlsb j).1.trans (hlsb j).2) (le_max_left _ _), min_le_left _ _⟩
  -- price errors are nonincreasing
  have hDle : ∀ k, D k ≤ D 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := step k
      have : 0 ≤ α k * μ * E k := mul_nonneg (mul_nonneg (hα k).le hμ.le) (hE0 k)
      change D (k + 1) ≤ D k - α k * μ * E k at *
      linarith
  -- Cauchy–Schwarz for the price-to-flow map
  have hCS : ∀ d : J → ℝ, ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ (∑ j, d j ^ 2) * C0 := by
    intro d
    calc ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ ∑ ip, ((∑ j, d j ^ 2) * ∑ j, g j ip ^ 2) :=
          Finset.sum_le_sum fun ip _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j, d j ^ 2) * ∑ ip, ∑ j, g j ip ^ 2 := by rw [Finset.mul_sum]
      _ = (∑ j, d j ^ 2) * C0 := by rw [hC0, Finset.sum_comm]
  -- the flow errors are bounded
  set R2 := D 0 * C0 / μ ^ 2 with hR2
  have hEb : ∀ k, E k ≤ R2 := by
    intro k
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam k) xstar (xs (lam k))
      hxstar (hxs _ (hnn k))).2
    have h2 := hCS (fun j => lam k j - ls j)
    rw [hR2, le_div_iff₀ (by positivity)]
    have : D k * C0 ≤ D 0 * C0 := mul_le_mul_of_nonneg_right (hDle k) hC00
    change μ ^ 2 * E k ≤ _ at h
    nlinarith
  have hR20 : 0 ≤ R2 := (hE0 0).trans (hEb 0)
  -- excess emissions are bounded
  set β := ∑ j, (Gt j xstar - B j) ^ 2 with hβ
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set W := 2 * (C0 * R2 + β) with hW
  have hW0 : 0 ≤ W := by positivity
  have hexc : ∀ k, ∑ j, (Gt j (xs (lam k)) - B j) ^ 2 ≤ W := by
    intro k
    have hj : ∀ j, (Gt j (xs (lam k)) - B j) ^ 2 ≤
        2 * ((∑ ip, g j ip ^ 2) * E k) + 2 * (Gt j xstar - B j) ^ 2 := by
      intro j
      have hd : Gt j (xs (lam k)) - Gt j xstar = ∑ ip, g j ip * (xs (lam k) ip - xstar ip) := by
        simp only [hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
      have hcs : (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ (∑ ip, g j ip ^ 2) * E k := by
        rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      nlinarith [sq_nonneg (Gt j (xs (lam k)) - Gt j xstar - (Gt j xstar - B j))]
    calc ∑ j, (Gt j (xs (lam k)) - B j) ^ 2
        ≤ ∑ j, (2 * ((∑ ip, g j ip ^ 2) * E k) + 2 * (Gt j xstar - B j) ^ 2) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = 2 * (C0 * E k) + 2 * β := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ W := by
          have := mul_le_mul_of_nonneg_left (hEb k) hC00
          rw [hW]; linarith
  -- one price step (after the first) is short
  have hpstep : ∀ k, ∑ j, (lam (k + 2) j - lam (k + 1) j) ^ 2 ≤ α (k + 1) ^ 2 * W := by
    intro k
    have hj : ∀ j, (lam (k + 2) j - lam (k + 1) j) ^ 2 ≤
        α (k + 1) ^ 2 * (Gt j (xs (lam (k + 1))) - B j) ^ 2 := by
      intro j
      set a := lam (k + 1) j + α (k + 1) * (Gt j (xs (lam (k + 1))) - B j)
      set b := lam (k + 1) j
      have hb : b = min (hi j) (max (lo j) b) := by
        rw [max_eq_right (hbox k j).1, min_eq_right (hbox k j).2]
      have hk2 : lam (k + 2) j = min (hi j) (max (lo j) a) := hstep (k + 1) j
      have hm := abs_max_sub_max_le_abs a b (lo j)
      rw [max_comm a (lo j), max_comm b (lo j)] at hm
      have hn := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
      rw [sub_self, abs_zero] at hn
      have h : |lam (k + 2) j - lam (k + 1) j| ≤ |a - b| := by
        rw [hk2]; conv_lhs => rw [show lam (k + 1) j = b from rfl, hb]
        exact hn.trans (max_le (abs_nonneg _) hm)
      have heq : a - b = α (k + 1) * (Gt j (xs (lam (k + 1))) - B j) := by
        simp only [a, b]; ring
      rw [heq] at h
      calc (lam (k + 2) j - lam (k + 1) j) ^ 2 = |lam (k + 2) j - lam (k + 1) j| ^ 2 :=
            (sq_abs _).symm
        _ ≤ |α (k + 1) * (Gt j (xs (lam (k + 1))) - B j)| ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = α (k + 1) ^ 2 * (Gt j (xs (lam (k + 1))) - B j) ^ 2 := by rw [sq_abs, mul_pow]
    calc ∑ j, (lam (k + 2) j - lam (k + 1) j) ^ 2
        ≤ ∑ j, α (k + 1) ^ 2 * (Gt j (xs (lam (k + 1))) - B j) ^ 2 :=
          Finset.sum_le_sum fun j _ => hj j
      _ = α (k + 1) ^ 2 * ∑ j, (Gt j (xs (lam (k + 1))) - B j) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ α (k + 1) ^ 2 * W := mul_le_mul_of_nonneg_left (hexc (k + 1)) (sq_nonneg _)
  -- one flow step is short
  have hfstep : ∀ k, μ ^ 2 * ∑ ip, (xs (lam (k + 2)) ip - xs (lam (k + 1)) ip) ^ 2 ≤
      α (k + 1) ^ 2 * (W * C0) := by
    intro k
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g (lam (k + 1)) (lam (k + 2))
      (xs (lam (k + 1))) (xs (lam (k + 2))) (hxs _ (hnn (k + 1))) (hxs _ (hnn (k + 2)))).2
    have h2 := hCS (fun j => lam (k + 2) j - lam (k + 1) j)
    have h3 := mul_le_mul_of_nonneg_right (hpstep k) hC00
    nlinarith
  -- the flow error changes by O(α_k)
  set Q := 4 * W * C0 * R2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hEstep' : ∀ k, |E (k + 2) - E (k + 1)| ≤ (Real.sqrt Q / μ + 1) * α (k + 1) := by
    intro k
    set u : N.Flow := fun ip => xs (lam (k + 2)) ip - xstar ip
    set v : N.Flow := fun ip => xs (lam (k + 1)) ip - xstar ip
    have hdiff : E (k + 2) - E (k + 1) = ∑ ip, (u ip - v ip) * (u ip + v ip) := by
      simp only [hE, u, v, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
    have huv : ∑ ip, (u ip - v ip) ^ 2 = ∑ ip, (xs (lam (k + 2)) ip - xs (lam (k + 1)) ip) ^ 2 :=
      Finset.sum_congr rfl fun ip _ => by simp only [u, v]; ring
    have hplus : ∑ ip, (u ip + v ip) ^ 2 ≤ 4 * R2 := by
      have : ∑ ip, (u ip + v ip) ^ 2 ≤ ∑ ip, (2 * u ip ^ 2 + 2 * v ip ^ 2) :=
        Finset.sum_le_sum fun ip _ => by nlinarith [sq_nonneg (u ip - v ip)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      have h1 := hEb (k + 2)
      have h2 := hEb (k + 1)
      change ∑ ip, u ip ^ 2 ≤ R2 at h1
      change ∑ ip, v ip ^ 2 ≤ R2 at h2
      linarith
    have hsq : (E (k + 2) - E (k + 1)) ^ 2 ≤
        (∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2 := by
      rw [hdiff]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hkey : (μ * (E (k + 2) - E (k + 1))) ^ 2 ≤ (α (k + 1) * Real.sqrt Q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ0]
      have hf := hfstep k
      rw [← huv] at hf
      have hp0 : 0 ≤ ∑ ip, (u ip + v ip) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc μ ^ 2 * (E (k + 2) - E (k + 1)) ^ 2
          ≤ μ ^ 2 * ((∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (μ ^ 2 * ∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2 := by ring
        _ ≤ (α (k + 1) ^ 2 * (W * C0)) * (4 * R2) := mul_le_mul hf hplus hp0 (by positivity)
        _ = α (k + 1) ^ 2 * Q := by rw [hQ]; ring
    have habs : |μ * (E (k + 2) - E (k + 1))| ≤ α (k + 1) * Real.sqrt Q := by
      exact abs_le_of_sq_le_sq' hkey (mul_nonneg (hα (k + 1)).le (Real.sqrt_nonneg _)) |>
        fun h => abs_le.mpr h
    rw [abs_mul, abs_of_pos hμ] at habs
    have : |E (k + 2) - E (k + 1)| ≤ α (k + 1) * Real.sqrt Q / μ := by
      rw [le_div_iff₀ hμ]; linarith
    have e : α (k + 1) * Real.sqrt Q / μ = Real.sqrt Q / μ * α (k + 1) := by ring
    rw [e] at this
    nlinarith [(hα (k + 1)).le]
  have hEstep : ∀ k, |E (k + 1) - E k| ≤ (Real.sqrt Q / μ + R2 / α 0 + 1) * α k := by
    intro k
    cases k with
    | zero =>
      have h1 := hEb 1
      have h2 := hEb 0
      have : |E 1 - E 0| ≤ R2 := abs_sub_le_iff.mpr ⟨by linarith [hE0 0], by linarith [hE0 1]⟩
      have e : R2 / α 0 * α 0 = R2 := by field_simp [(hα 0).ne']
      have : 0 ≤ (Real.sqrt Q / μ + 1) * α 0 :=
        mul_nonneg (by positivity) (hα 0).le
      nlinarith
    | succ k =>
      have h := hEstep' k
      have : 0 ≤ R2 / α 0 * α (k + 1) := mul_nonneg (div_nonneg hR20 (hα 0).le) (hα _).le
      nlinarith
  refine MCross.tendsto_zero E α (Real.sqrt Q / μ + R2 / α 0 + 1) (D 0 / μ) hE0 (fun k => (hα k).le)
    (by have := div_nonneg hR20 (hα 0).le; positivity) hEstep (fun n => ?_) (hliminf hdiv)
  rw [le_div_iff₀ hμ]
  have := hsumb n
  linarith
