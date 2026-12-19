-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_variable_step_flow_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:54:17.629831+00:00
-- url     : https://prove2.me/submissions/300f3cf6-ead6-4add-a623-a0a11aa6faaa

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_da.hex_21.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step
import Theorems.hex_54.hex_fb.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step_summable
import Theorems.hex_57.hex_2a.Thm_CarbonPricingTraffic_slowly_varying_tendsto_zero
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (hdiv : ¬ Summable α) :
    Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) := by
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hbox : ∀ k j, lo j ≤ lam (k + 1) j ∧ lam (k + 1) j ≤ hi j := by
    intro k j
    rw [hstep k j]
    exact ⟨le_min (hlohi j) (le_max_left _ _), min_le_left _ _⟩
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => exact (hlo j).trans (hbox k j).1
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  have hbnd := section_7_price_corridor_noisy_variable_step N τ μ hμ hsm g B α hα
    (fun k => (hαC k).trans (by linarith)) xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0
    obs hstep
  have hsumb := section_7_price_corridor_noisy_variable_step_summable N τ μ hμ hsm
    g B α hα hαC xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0 obs hstep S hS
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  set C0 := ∑ j, ∑ ip, g j ip ^ 2 with hC0
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC00 : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS0 : 0 ≤ S := by simpa using hS 0
  have hV0 : 0 ≤ V := (Real.sqrt_nonneg _).trans (hV 0)
  set r := Real.sqrt (D 0) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set Dm := (r + S) ^ 2 with hDm
  have hDle : ∀ k, D k ≤ Dm := by
    intro k
    have h1 : Real.sqrt (D k) ≤ r + S := (hbnd k).trans (by linarith [hS k])
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (hD0 k)] at h2
  -- price errors are bounded
  -- Cauchy–Schwarz for the price-to-flow map
  have hCS : ∀ d : J → ℝ, ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ (∑ j, d j ^ 2) * C0 := by
    intro d
    calc ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ ∑ ip, ((∑ j, d j ^ 2) * ∑ j, g j ip ^ 2) :=
          Finset.sum_le_sum fun ip _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j, d j ^ 2) * ∑ ip, ∑ j, g j ip ^ 2 := by rw [Finset.mul_sum]
      _ = (∑ j, d j ^ 2) * C0 := by rw [hC0, Finset.sum_comm]
  -- the flow errors are bounded
  set R2 := Dm * C0 / μ ^ 2 with hR2
  have hEb : ∀ k, E k ≤ R2 := by
    intro k
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam k) xstar (xs (lam k))
      hxstar (hxs _ (hnn k))).2
    have h2 := hCS (fun j => lam k j - ls j)
    rw [hR2, le_div_iff₀ (pow_pos hμ 2)]
    have : D k * C0 ≤ Dm * C0 := mul_le_mul_of_nonneg_right (hDle k) hC00
    change μ ^ 2 * E k ≤ _ at h
    linarith
  have hR20 : 0 ≤ R2 := (hE0 0).trans (hEb 0)
  -- excess emissions are bounded
  set β := ∑ j, (Gt j xstar - B j) ^ 2 with hβ
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set W := 2 * (C0 * R2 + β) with hW
  have hW0 : 0 ≤ W := by rw [hW]; exact mul_nonneg zero_le_two (add_nonneg (mul_nonneg hC00 hR20) hβ0)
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
  -- one price step is short
  set W' := 2 * (W + V ^ 2) with hW'
  have hW'0 : 0 ≤ W' := by rw [hW']; exact mul_nonneg zero_le_two (add_nonneg hW0 (sq_nonneg V))
  have hpstep : ∀ k, (∀ j, lo j ≤ lam k j ∧ lam k j ≤ hi j) →
      ∑ j, (lam (k + 1) j - lam k j) ^ 2 ≤ α k ^ 2 * W' := by
    intro k hbk
    have hj : ∀ j, (lam (k + 1) j - lam k j) ^ 2 ≤ α k ^ 2 * (obs k j - B j) ^ 2 := by
      intro j
      rw [hstep k j]
      have h := hclamp j (lam k j + α k * (obs k j - B j)) (lam k j)
      rw [max_eq_right (hbk j).1, min_eq_right (hbk j).2] at h
      have heq : lam k j + α k * (obs k j - B j) - lam k j = α k * (obs k j - B j) := by ring
      rw [heq] at h
      calc (min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))) - lam k j) ^ 2
          = |min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))) - lam k j| ^ 2 :=
            (sq_abs _).symm
        _ ≤ |α k * (obs k j - B j)| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = α k ^ 2 * (obs k j - B j) ^ 2 := by rw [sq_abs, mul_pow]
    have hν2 : ∑ j, (obs k j - Gt j (xs (lam k))) ^ 2 ≤ V ^ 2 := by
      have h1 := Real.sq_sqrt (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        sq_nonneg (obs k j - Gt j (xs (lam k))))
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hV k) 2
      simp only [hGt] at h1 h2 ⊢
      linarith
    have hob : ∑ j, (obs k j - B j) ^ 2 ≤ W' := by
      have : ∑ j, (obs k j - B j) ^ 2 ≤
          ∑ j, (2 * (Gt j (xs (lam k)) - B j) ^ 2 + 2 * (obs k j - Gt j (xs (lam k))) ^ 2) :=
        Finset.sum_le_sum fun j _ => by
          nlinarith [sq_nonneg (Gt j (xs (lam k)) - B j - (obs k j - Gt j (xs (lam k))))]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      have := hexc k
      rw [hW']; linarith
    calc ∑ j, (lam (k + 1) j - lam k j) ^ 2 ≤ ∑ j, α k ^ 2 * (obs k j - B j) ^ 2 :=
          Finset.sum_le_sum fun j _ => hj j
      _ = α k ^ 2 * ∑ j, (obs k j - B j) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ α k ^ 2 * W' := mul_le_mul_of_nonneg_left hob (sq_nonneg _)
  -- one flow step is short
  have hfstep : ∀ k, (∀ j, lo j ≤ lam k j ∧ lam k j ≤ hi j) →
      μ ^ 2 * ∑ ip, (xs (lam (k + 1)) ip - xs (lam k) ip) ^ 2 ≤ α k ^ 2 * (W' * C0) := by
    intro k hbk
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g (lam k) (lam (k + 1))
      (xs (lam k)) (xs (lam (k + 1))) (hxs _ (hnn k)) (hxs _ (hnn (k + 1)))).2
    have h2 := hCS (fun j => lam (k + 1) j - lam k j)
    have h3 := mul_le_mul_of_nonneg_right (hpstep k hbk) hC00
    have e : α k ^ 2 * W' * C0 = α k ^ 2 * (W' * C0) := by ring
    linarith
  -- the flow error changes by O(α_k)
  set Q := 4 * W' * C0 * R2 with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW'0) hC00) hR20
  have hEstep1 : ∀ k, (∀ j, lo j ≤ lam k j ∧ lam k j ≤ hi j) →
      |E (k + 1) - E k| ≤ (Real.sqrt Q / μ + 1) * α k := by
    intro k hbk
    set u : N.Flow := fun ip => xs (lam (k + 1)) ip - xstar ip
    set v : N.Flow := fun ip => xs (lam k) ip - xstar ip
    have hdiff : E (k + 1) - E k = ∑ ip, (u ip - v ip) * (u ip + v ip) := by
      simp only [hE, u, v, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
    have huv : ∑ ip, (u ip - v ip) ^ 2 = ∑ ip, (xs (lam (k + 1)) ip - xs (lam k) ip) ^ 2 :=
      Finset.sum_congr rfl fun ip _ => by simp only [u, v]; ring
    have hplus : ∑ ip, (u ip + v ip) ^ 2 ≤ 4 * R2 := by
      have : ∑ ip, (u ip + v ip) ^ 2 ≤ ∑ ip, (2 * u ip ^ 2 + 2 * v ip ^ 2) :=
        Finset.sum_le_sum fun ip _ => by nlinarith [sq_nonneg (u ip - v ip)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      have h1 := hEb (k + 1)
      have h2 := hEb k
      change ∑ ip, u ip ^ 2 ≤ R2 at h1
      change ∑ ip, v ip ^ 2 ≤ R2 at h2
      linarith
    have hsq : (E (k + 1) - E k) ^ 2 ≤
        (∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2 := by
      rw [hdiff]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hkey : (μ * (E (k + 1) - E k)) ^ 2 ≤ (α k * Real.sqrt Q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ0]
      have hf := hfstep k hbk
      rw [← huv] at hf
      have hp0 : 0 ≤ ∑ ip, (u ip + v ip) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc μ ^ 2 * (E (k + 1) - E k) ^ 2
          ≤ μ ^ 2 * ((∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (μ ^ 2 * ∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2 := by ring
        _ ≤ (α k ^ 2 * (W' * C0)) * (4 * R2) := mul_le_mul hf hplus hp0 (mul_nonneg (sq_nonneg _) (mul_nonneg hW'0 hC00))
        _ = α k ^ 2 * Q := by rw [hQ]; ring
    have habs : |μ * (E (k + 1) - E k)| ≤ α k * Real.sqrt Q := by
      exact abs_le_of_sq_le_sq' hkey (mul_nonneg (hα k).le (Real.sqrt_nonneg _)) |>
        fun h => abs_le.mpr h
    rw [abs_mul, abs_of_pos hμ] at habs
    have : |E (k + 1) - E k| ≤ α k * Real.sqrt Q / μ := by
      rw [le_div_iff₀ hμ]; linarith
    have e : α k * Real.sqrt Q / μ = Real.sqrt Q / μ * α k := by ring
    rw [e] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hα k).le)
  set K2 := Real.sqrt Q / μ + 1 + 2 * R2 / α 0 with hK2
  have hEstep : ∀ k, |E (k + 1) - E k| ≤ K2 * α k := by
    have hq0 : 0 ≤ Real.sqrt Q / μ + 1 := by
      have := div_nonneg (Real.sqrt_nonneg Q) hμ.le
      linarith
    have hr2 : 0 ≤ 2 * R2 / α 0 := div_nonneg (by linarith) (hα 0).le
    intro k
    cases k with
    | zero =>
      have h1 : |E 1 - E 0| ≤ 2 * R2 := by
        rw [abs_le]; constructor <;> linarith [hEb 0, hEb 1, hE0 0, hE0 1]
      have h2 : 2 * R2 = 2 * R2 / α 0 * α 0 := by field_simp [(hα 0).ne']
      have h3 : 2 * R2 / α 0 * α 0 ≤ K2 * α 0 :=
        mul_le_mul_of_nonneg_right (by linarith) (hα 0).le
      linarith
    | succ k =>
      exact (hEstep1 (k + 1) (hbox k)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (hα _).le)
  have hliminf : ∀ ε > 0, ∀ n₀ : ℕ, ∃ k ≥ n₀, E k < ε := by
    intro ε hε n₀
    by_contra hcon
    push Not at hcon
    apply hdiv
    refine summable_of_sum_range_le (c := ∑ k ∈ Finset.range n₀, α k +
      (Dm + 2 * S ^ 2) / μ / ε) (fun k => (hα k).le) fun n => ?_
    have hmono : ∑ k ∈ Finset.range n, α k ≤ ∑ k ∈ Finset.range (n₀ + n), α k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun k _ _ => (hα k).le
    have hsplit := Finset.sum_range_add_sum_Ico α (show n₀ ≤ n₀ + n by omega)
    have hIco : ε * ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k ≤
        ∑ k ∈ Finset.range (n₀ + n), α k * E k := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.Ico n₀ (n₀ + n), ε * α k
          ≤ ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k * E k :=
            Finset.sum_le_sum fun k hk => by
              have := mul_le_mul_of_nonneg_left (hcon k (Finset.mem_Ico.mp hk).1) (hα k).le
              linarith
        _ ≤ ∑ k ∈ Finset.range (n₀ + n), α k * E k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
              fun k _ _ => mul_nonneg (hα k).le (hE0 k)
    have hb := hsumb (n₀ + n)
    have hq : ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k ≤ (Dm + 2 * S ^ 2) / μ / ε := by
      rw [le_div_iff₀ hε, le_div_iff₀ hμ]
      have h1 := mul_le_mul_of_nonneg_left hIco hμ.le
      have e : (∑ k ∈ Finset.Ico n₀ (n₀ + n), α k) * ε * μ =
          μ * (ε * ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k) := by ring
      rw [e]
      exact h1.trans hb
    linarith
  have hK : 0 < K2 := by
    have := div_nonneg (Real.sqrt_nonneg Q) hμ.le
    have : 0 ≤ 2 * R2 / α 0 := div_nonneg (by linarith) (hα 0).le
    linarith
  have hsE : ∀ n, ∑ k ∈ Finset.range n, α k * E k ≤ (Dm + 2 * S ^ 2) / μ := by
    intro n
    rw [le_div_iff₀ hμ, mul_comm]
    exact hsumb n
  exact slowly_varying_tendsto_zero E α K2 ((Dm + 2 * S ^ 2) / μ) hE0
    (fun k => (hα k).le) hK hEstep hsE hliminf
