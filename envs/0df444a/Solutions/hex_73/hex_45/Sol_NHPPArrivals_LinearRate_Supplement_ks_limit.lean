-- Prove2me | solution 1 for NHPPArrivals.LinearRate.Supplement.ks_limit
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:52.56605+00:00
-- url     : https://prove2.me/submissions/517fabfa-6ae2-4af8-811d-7fb2c42924cb

import Mathlib
import Definitions.hex_af.hex_c1.Def_NHPPArrivals_LinearRate_Supplement_KSTest

open NHPPArrivals
open NHPPArrivals.LinearRate
open NHPPArrivals.LinearRate.Supplement

open MeasureTheory Filter Topology

theorem solution {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (lam : ℝ → ℝ) (T : ℝ) (hrate : AdmissibleRate lam T)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (hN : IsNHPP P lam T N X)
    (Y : (n : ℕ) → Ξ → Fin n → ℝ) (hY : ConditionalRows P N X T Q Y) :
    ∀ᵐ ξ ∂Q, Tendsto (fun n : ℕ => ks (Y n ξ))
      atTop (𝓝 (degree (condCdf lam T))) := by
        set_option maxHeartbeats 4000000 in (
        obtain ⟨hT, hint, hnn, -⟩ := hrate
        obtain ⟨⟨hNmeas, hXmeas, hpath⟩, hinc⟩ := hN
        have hpois : ∀ (r : NNReal) (k : ℕ), ProbabilityTheory.poissonMeasure r {k} =
            ENNReal.ofReal (Real.exp (-(r:ℝ)) * (r:ℝ) ^ k / k.factorial) := by
          intro r k
          rw [ProbabilityTheory.poissonMeasure, Measure.sum_apply _ (measurableSet_singleton k)]
          simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k), smul_eq_mul]
          rw [tsum_eq_single k]
          · simp
          · intro b hb; simp [Set.indicator, hb]
        have hII : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T → IntervalIntegrable lam volume u v :=
          fun u v hu huv hv => hint.mono_set (by
            rw [Set.uIcc_of_le huv, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hu hv)
        have hnn' : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T → 0 ≤ ∫ s in u..v, lam s :=
          fun u v hu huv hv => intervalIntegral.integral_nonneg huv
            (fun s hs => hnn s ⟨hu.trans hs.1, hs.2.trans hv⟩)
        obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ∫ s in (0:ℝ)..T, lam s := ⟨_, rfl⟩
        have hcum : cumRate lam T = Λ := hΛ ▸ rfl
        have hΛnn : 0 ≤ Λ := hΛ ▸ hnn' 0 T le_rfl hT.le le_rfl
        have hgoodpath : ∀ᵐ ω ∂P, N 0 ω = 0 ∧ (∀ t ∈ Set.Icc (0:ℝ) T, N t ω ≤ N T ω) ∧
            ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 → N T ω = n →
              (Finset.univ.filter (fun i : Fin n => X (i:ℕ) ω / T ≤ t)).card = N (t*T) ω := by
          filter_upwards [hpath] with ω hω
          obtain ⟨-, hX, hc⟩ := hω
          refine ⟨?_, ?_, ?_⟩
          · rw [hc 0 ⟨le_rfl, hT.le⟩, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j hj
            exact not_le.2 (hX j (Finset.mem_range.1 hj)).1
          · intro t ht
            rw [hc t ht]
            exact (Finset.card_filter_le _ _).trans (by simp)
          · intro n t ht hn
            have htT : t * T ∈ Set.Icc (0:ℝ) T :=
              ⟨mul_nonneg ht.1 hT.le, mul_le_of_le_one_left hT.le ht.2⟩
            rw [hc _ htT, hn, Finset.card_filter, Finset.card_filter]
            rw [← Fin.sum_univ_eq_sum_range (fun j => if X j ω ≤ t * T then 1 else 0) n]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [div_le_iff₀ hT]
        have hPN : ∀ n : ℕ, P {ω | N T ω = n} =
            ENNReal.ofReal (Real.exp (-Λ) * Λ ^ n / n.factorial) := by
          intro n
          have h := hinc 1 ![0] ![T] ![n] (by intro i; fin_cases i; simp [hT.le])
            (by intro i j hij; fin_cases i; fin_cases j; simp at hij)
          rw [Fin.prod_univ_one] at h
          simp only [Matrix.cons_val_fin_one, Matrix.cons_val_zero] at h
          rw [hpois, ← hΛ, Real.coe_toNNReal _ hΛnn] at h
          rw [← h]
          apply measure_congr
          refine Filter.eventuallyEq_set.2 ?_
          filter_upwards [hgoodpath] with ω hω
          simp [hω.1]
        have hjoint : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ j n : ℕ, j ≤ n →
            P {ω | N (t*T) ω = j ∧ N T ω = n} =
              ENNReal.ofReal (Real.exp (-(cumRate lam (t*T))) * (cumRate lam (t*T)) ^ j / j.factorial *
                (Real.exp (-(Λ - cumRate lam (t*T))) * (Λ - cumRate lam (t*T)) ^ (n-j)
                  / (n-j).factorial)) := by
          intro t ht j n hjn
          have htT0 : 0 ≤ t * T := mul_nonneg ht.1 hT.le
          have htT1 : t * T ≤ T := mul_le_of_le_one_left hT.le ht.2
          have ha : (∫ s in (0:ℝ)..t*T, lam s) = cumRate lam (t*T) := rfl
          have hb : (∫ s in t*T..T, lam s) = Λ - cumRate lam (t*T) := by
            rw [eq_sub_iff_add_eq, add_comm, ← ha, hΛ,
              intervalIntegral.integral_add_adjacent_intervals (hII _ _ le_rfl htT0 htT1)
                (hII _ _ htT0 htT1 le_rfl)]
          have ha0 : 0 ≤ cumRate lam (t*T) := ha ▸ hnn' 0 (t*T) le_rfl htT0 htT1
          have hb0 : 0 ≤ Λ - cumRate lam (t*T) := hb ▸ hnn' _ _ htT0 htT1 le_rfl
          have h := hinc 2 ![0, t*T] ![t*T, T] ![j, n-j]
            (by intro i; fin_cases i <;> simp [htT0, htT1])
            (by intro i k hik; fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | exact Or.inl le_rfl | exact Or.inr le_rfl)
          rw [Fin.prod_univ_two] at h
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
          rw [hpois, hpois, ha, hb, Real.coe_toNNReal _ ha0, Real.coe_toNNReal _ hb0,
            ← ENNReal.ofReal_mul (by positivity)] at h
          rw [← h]
          apply measure_congr
          refine Filter.eventuallyEq_set.2 ?_
          filter_upwards [hgoodpath] with ω hω
          have h1 := hω.2.1 (t*T) ⟨htT0, htT1⟩
          simp only [Set.mem_setOf_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, hω.1]
          omega
        have hPNne : ∀ n : ℕ, P {ω | N T ω = n} ≠ 0 := by
          intro n h0
          have h1 := congrArg (fun μ => μ Set.univ) (hY n).2
          simp only [Measure.map_apply (hY n).1 MeasurableSet.univ, Set.preimage_univ,
            measure_univ] at h1
          rw [conditionalVectorLaw, Measure.restrict_eq_zero.2 h0, smul_zero, Measure.map_zero] at h1
          simp at h1
        have hΛpos : 0 < Λ := by
          have := hPNne 1
          rw [hPN, Ne, ENNReal.ofReal_eq_zero, not_le] at this
          rcases hΛnn.lt_or_eq with h | h
          · exact h
          · rw [← h] at this; simp at this
        have hFrange : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ condCdf lam T t ∧ condCdf lam T t ≤ 1 := by
          intro t ht
          have htT0 : 0 ≤ t * T := mul_nonneg ht.1 hT.le
          have htT1 : t * T ≤ T := mul_le_of_le_one_left hT.le ht.2
          have ha0 : 0 ≤ cumRate lam (t*T) := hnn' 0 (t*T) le_rfl htT0 htT1
          have hb : (∫ s in t*T..T, lam s) = Λ - cumRate lam (t*T) := by
            rw [eq_sub_iff_add_eq, add_comm, hΛ, cumRate,
              intervalIntegral.integral_add_adjacent_intervals (hII _ _ le_rfl htT0 htT1)
                (hII _ _ htT0 htT1 le_rfl)]
          have hb0 : 0 ≤ Λ - cumRate lam (t*T) := hb ▸ hnn' _ _ htT0 htT1 le_rfl
          rw [condCdf, hcum]
          exact ⟨div_nonneg ha0 hΛnn, div_le_one_of_le₀ (by linarith) hΛnn⟩
        have halg : ∀ (a : ℝ) (j n : ℕ), j ≤ n →
            (Real.exp (-Λ) * Λ ^ n / n.factorial)⁻¹ * (Real.exp (-a) * a ^ j / j.factorial *
              (Real.exp (-(Λ - a)) * (Λ - a) ^ (n-j) / (n-j).factorial)) =
              (n.choose j : ℝ) * (a / Λ) ^ j * (1 - a / Λ) ^ (n - j) := by
          intro a j n hjn
          rw [Nat.cast_choose ℝ hjn, one_sub_div hΛpos.ne']
          have hn : Λ ^ n = Λ ^ j * Λ ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hjn]
          have he : Real.exp (-Λ) = Real.exp (-a) * Real.exp (-(Λ - a)) := by
            rw [← Real.exp_add]; ring_nf
          rw [hn, he, div_pow, div_pow]
          have : (0:ℝ) < Real.exp (-a) := Real.exp_pos _
          have : (0:ℝ) < Real.exp (-(Λ - a)) := Real.exp_pos _
          have : (0:ℝ) < (j.factorial : ℝ) := by positivity
          have : (0:ℝ) < ((n-j).factorial : ℝ) := by positivity
          have : (0:ℝ) < (n.factorial : ℝ) := by positivity
          have : (0:ℝ) < Λ ^ j := by positivity
          have : (0:ℝ) < Λ ^ (n-j) := by positivity
          field_simp
        have hg : ∀ n : ℕ, Measurable (fun ω (i : Fin n) => X (i:ℕ) ω / T) :=
          fun n => measurable_pi_lambda _ (fun i => (hXmeas i).div_const T)
        have hcardmeas : ∀ (n : ℕ) (t : ℝ),
            Measurable (fun x : Fin n → ℝ => (Finset.univ.filter (fun i => x i ≤ t)).card) := by
          intro n t
          simp only [Finset.card_filter]
          exact Finset.measurable_sum _ (fun i _ => Measurable.ite
            (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const measurable_const)
        have hbin : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ (n : ℕ) (q : ℕ → Prop) [DecidablePred q],
            Q {ξ | q ((Finset.univ.filter (fun i => Y n ξ i ≤ t)).card)} ≤
              ENNReal.ofReal (∑ j ∈ (Finset.range (n+1)).filter q,
                (n.choose j : ℝ) * condCdf lam T t ^ j * (1 - condCdf lam T t) ^ (n-j)) := by
          intro t ht n q _
          have htT0 : 0 ≤ t * T := mul_nonneg ht.1 hT.le
          have htT1 : t * T ≤ T := mul_le_of_le_one_left hT.le ht.2
          let S : Set (Fin n → ℝ) := {x | q ((Finset.univ.filter (fun i => x i ≤ t)).card)}
          have hSm : MeasurableSet S := hcardmeas n t (MeasurableSet.of_discrete)
          calc Q {ξ | q ((Finset.univ.filter (fun i => Y n ξ i ≤ t)).card)} = Q (Y n ⁻¹' S) := rfl
            _ ≤ Q.map (Y n) S := Measure.le_map_apply (hY n).1.aemeasurable S
            _ = (P {ω | N T ω = n})⁻¹ *
                  P ((fun ω (i : Fin n) => X (i:ℕ) ω / T) ⁻¹' S ∩ {ω | N T ω = n}) := by
                rw [(hY n).2, conditionalVectorLaw, Measure.map_apply (hg n) hSm, Measure.smul_apply,
                  Measure.restrict_apply (hg n hSm), smul_eq_mul]
            _ ≤ (P {ω | N T ω = n})⁻¹ *
                  ∑ j ∈ (Finset.range (n+1)).filter q, P {ω | N (t*T) ω = j ∧ N T ω = n} := by
                gcongr
                refine (measure_mono_ae ?_).trans (measure_biUnion_finset_le
                  ((Finset.range (n+1)).filter q) (fun j => {ω | N (t*T) ω = j ∧ N T ω = n}))
                filter_upwards [hgoodpath] with ω hω hmem
                obtain ⟨h1, h2⟩ := hmem
                simp only [Set.mem_preimage, Set.mem_setOf_eq, S] at h1 h2
                have hc := hω.2.2 n t ht h2
                have hle := hω.2.1 (t*T) ⟨htT0, htT1⟩
                refine Set.mem_iUnion₂.2 ⟨N (t*T) ω, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_range]
                  exact ⟨by omega, hc ▸ h1⟩
                · exact ⟨rfl, h2⟩
            _ = ENNReal.ofReal (∑ j ∈ (Finset.range (n+1)).filter q,
                (n.choose j : ℝ) * condCdf lam T t ^ j * (1 - condCdf lam T t) ^ (n-j)) := by
                have hy : 0 < Real.exp (-Λ) * Λ ^ n / n.factorial := by positivity
                rw [Finset.sum_congr rfl (fun j hj => hjoint t ht j n (by
                  simp only [Finset.mem_filter, Finset.mem_range] at hj; omega)), hPN,
                  ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by
                    have : 0 ≤ cumRate lam (t*T) := hnn' 0 (t*T) le_rfl htT0 htT1
                    have hb : (∫ s in t*T..T, lam s) = Λ - cumRate lam (t*T) := by
                      rw [eq_sub_iff_add_eq, add_comm, hΛ, cumRate,
                        intervalIntegral.integral_add_adjacent_intervals (hII _ _ le_rfl htT0 htT1)
                          (hII _ _ htT0 htT1 le_rfl)]
                    have : 0 ≤ Λ - cumRate lam (t*T) := hb ▸ hnn' _ _ htT0 htT1 le_rfl
                    positivity),
                  ← ENNReal.ofReal_inv_of_pos hy, ← ENNReal.ofReal_mul (inv_nonneg.2 hy.le),
                  Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl (fun j hj => ?_)
                simp only [Finset.mem_filter, Finset.mem_range] at hj
                rw [halg _ j n (by omega), condCdf, hcum]
        have hexp : ∀ p x : ℝ, 0 ≤ p → p ≤ 1 → |x| ≤ 1 →
            p * Real.exp x + (1 - p) ≤ Real.exp (p * x + x^2) := by
          intro p x hp0 hp1 hx
          have h1 := Real.abs_exp_sub_one_sub_id_le hx
          have h2 : Real.exp x ≤ 1 + x + x^2 := by linarith [(abs_le.1 h1).2]
          have h3 := Real.add_one_le_exp (p * x + x^2)
          have h4 := mul_le_mul_of_nonneg_left h2 hp0
          have h5 := mul_nonneg (sub_nonneg.2 hp1) (sq_nonneg x)
          have h6 : p * (1 + x + x^2) + (1 - p) = p * x + x^2 + 1 - (1 - p) * x^2 := by ring
          linarith
        have htail : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ (n : ℕ) (c : ℝ)
            (q : ℕ → Prop) [DecidablePred q], (∀ j, q j → 0 ≤ x * (j - c)) →
            ∑ j ∈ (Finset.range (n+1)).filter q, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n-j) ≤
              Real.exp (-(x*c)) * Real.exp (p * x + x^2) ^ n := by
          intro p hp0 hp1 x hx n c q _ hq
          calc ∑ j ∈ (Finset.range (n+1)).filter q, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n-j)
              ≤ ∑ j ∈ (Finset.range (n+1)).filter q,
                  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n-j) * Real.exp (x * (j - c)) := by
                refine Finset.sum_le_sum (fun j hj => ?_)
                have : 0 ≤ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n-j) := by
                  have := sub_nonneg.2 hp1; positivity
                exact le_mul_of_one_le_right this
                  (Real.one_le_exp (hq j (Finset.mem_filter.1 hj).2))
            _ ≤ ∑ j ∈ Finset.range (n+1),
                  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n-j) * Real.exp (x * (j - c)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun j _ _ => ?_)
                have := sub_nonneg.2 hp1; positivity
            _ = Real.exp (-(x*c)) * (p * Real.exp x + (1 - p)) ^ n := by
                rw [add_pow, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                have : Real.exp (x * (j - c)) = Real.exp (-(x*c)) * Real.exp x ^ j := by
                  rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
                rw [this]; ring
            _ ≤ Real.exp (-(x*c)) * Real.exp (p * x + x^2) ^ n := by
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                  (by have := mul_nonneg hp0 (Real.exp_pos x).le; linarith)
                  (hexp p x hp0 hp1 hx) n) (Real.exp_pos _).le
        have hBC : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            ∀ᵐ ξ ∂Q, ∀ᶠ n in atTop, |empiricalCdf (Y n ξ) t - condCdf lam T t| < ε := by
          intro t ht ε hε0 hε1
          have hbin' := hbin t ht
          obtain ⟨hp0, hp1⟩ := hFrange t ht
          generalize hpdef : condCdf lam T t = p at hp0 hp1 hbin' ⊢
          obtain ⟨r, hrdef⟩ : ∃ r, r = Real.exp (-(ε^2/4)) := ⟨_, rfl⟩
          have hr0 : 0 ≤ r := hrdef ▸ (Real.exp_pos _).le
          have hr1 : r < 1 := by
            rw [hrdef, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
          have hs : |ε/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          have hs' : |-(ε/2)| ≤ 1 := by rw [abs_neg]; exact hs
          let B : ℕ → Set Ξ := fun n => {ξ | ε ≤ |empiricalCdf (Y n ξ) t - p|}
          have hB : ∀ n, Q (B n) ≤ 2 * ENNReal.ofReal r ^ n := by
            intro n
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp only [pow_zero, mul_one]
              exact prob_le_one.trans (by norm_num)
            have hnpos : (0:ℝ) < n := Nat.cast_pos.2 hn
            have hsub : B n ⊆ {ξ | (fun j : ℕ => (n:ℝ) * (p + ε) ≤ j)
                  ((Finset.univ.filter (fun i => Y n ξ i ≤ t)).card)} ∪
                {ξ | (fun j : ℕ => (j:ℝ) ≤ n * (p - ε))
                  ((Finset.univ.filter (fun i => Y n ξ i ≤ t)).card)} := by
              intro ξ hξ
              simp only [B, Set.mem_setOf_eq, empiricalCdf] at hξ
              rcases le_abs'.1 hξ with h | h
              · 
                have := (div_le_iff₀ hnpos).1 (by linarith only [h] : ((Finset.univ.filter
                  (fun i => Y n ξ i ≤ t)).card : ℝ) / n ≤ p - ε)
                exact Or.inr (by show _ ≤ (n:ℝ) * (p - ε); linarith only [this])
              · 
                have := (le_div_iff₀ hnpos).1 (by linarith only [h] : p + ε ≤ ((Finset.univ.filter
                  (fun i => Y n ξ i ≤ t)).card : ℝ) / n)
                exact Or.inl (by show (n:ℝ) * (p + ε) ≤ _; linarith only [this])
            have hup := htail p hp0 hp1 (ε/2) hs n (n * (p + ε)) (fun j : ℕ => (n:ℝ) * (p + ε) ≤ j)
              (fun j hj => mul_nonneg (half_pos hε0).le (sub_nonneg.2 hj))
            have hq2 : ∀ j : ℕ, (j:ℝ) ≤ n * (p - ε) → 0 ≤ -(ε/2) * ((j:ℝ) - n * (p - ε)) := by
              intro j hj
              rw [neg_mul, ← mul_neg, neg_sub]
              exact mul_nonneg (by linarith only [hε0]) (sub_nonneg.2 hj)
            have hlow := htail p hp0 hp1 (-(ε/2)) hs' n (n * (p - ε)) (fun j : ℕ => (j:ℝ) ≤ n * (p - ε))
              hq2
            have e1 : Real.exp (-(ε / 2 * (n * (p + ε)))) * Real.exp (p * (ε / 2) + (ε / 2) ^ 2) ^ n
                = r ^ n := by
              rw [hrdef, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
            have e2 : Real.exp (-(-(ε / 2) * (n * (p - ε)))) *
                Real.exp (p * -(ε / 2) + (-(ε / 2)) ^ 2) ^ n = r ^ n := by
              rw [hrdef, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
            rw [e1] at hup
            rw [e2] at hlow
            calc Q (B n) ≤ Q _ := measure_mono hsub
              _ ≤ Q _ + Q _ := measure_union_le _ _
              _ ≤ ENNReal.ofReal (r^n) + ENNReal.ofReal (r^n) :=
                add_le_add ((hbin' n _).trans (ENNReal.ofReal_le_ofReal hup))
                  ((hbin' n _).trans (ENNReal.ofReal_le_ofReal hlow))
              _ = 2 * ENNReal.ofReal r ^ n := by rw [ENNReal.ofReal_pow hr0, two_mul]
          have hsum : ∑' n, Q (B n) ≠ ⊤ := by
            refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB)
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            exact ENNReal.mul_ne_top (by norm_num)
              (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hr1)).ne')
          have hae : ∀ᵐ ξ ∂Q, ∀ᶠ n in atTop, ξ ∉ B n := ae_eventually_notMem (μ := Q) (s := B) hsum
          exact hae.mono (fun ξ hξ => hξ.mono (fun n hn => not_le.1 hn))
        have hcont : ContinuousOn (condCdf lam T) (Set.Icc 0 1) := by
          have h1 : ContinuousOn (fun x => ∫ s in (0:ℝ)..x, lam s) (Set.uIcc 0 T) :=
            intervalIntegral.continuousOn_primitive_interval
              (by rw [Set.uIcc_of_le hT.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 hint)
          have h2 : ContinuousOn (fun t : ℝ => ∫ s in (0:ℝ)..t * T, lam s) (Set.Icc 0 1) :=
            h1.comp (continuous_id.mul continuous_const).continuousOn (fun t ht => by
              rw [Set.uIcc_of_le hT.le]
              exact ⟨mul_nonneg ht.1 hT.le, mul_le_of_le_one_left hT.le ht.2⟩)
          exact h2.div_const _
        have hUC := Metric.uniformContinuousOn_iff.1
          (isCompact_Icc.uniformContinuousOn_of_continuous hcont)
        have hbddF : BddAbove ((fun t => |condCdf lam T t - t|) '' Set.Icc (0:ℝ) 1) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨t, ht, rfl⟩
          have := hFrange t ht
          exact abs_sub_le_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hcomp : ∀ (G : ℝ → ℝ) (c : ℝ), BddAbove ((fun t => |G t - t|) '' Set.Icc (0:ℝ) 1) →
            (∀ t ∈ Set.Icc (0:ℝ) 1, |G t - condCdf lam T t| ≤ c) →
            |degree G - degree (condCdf lam T)| ≤ c := by
          intro G c hG h
          have hne : (Set.Icc (0:ℝ) 1).Nonempty := ⟨0, by simp⟩
          unfold degree
          rw [abs_sub_le_iff]; constructor
          · rw [sub_le_iff_le_add]
            apply csSup_le (hne.image _)
            rintro _ ⟨t, ht, rfl⟩
            have h1 : |condCdf lam T t - t| ≤ sSup ((fun t => |condCdf lam T t - t|) '' Set.Icc (0:ℝ) 1) :=
              le_csSup hbddF ⟨t, ht, rfl⟩
            have h2 := h t ht
            have h3 := abs_sub_le (G t) (condCdf lam T t) t
            dsimp only
            linarith
          · rw [sub_le_iff_le_add]
            apply csSup_le (hne.image _)
            rintro _ ⟨t, ht, rfl⟩
            have h1 : |G t - t| ≤ sSup ((fun t => |G t - t|) '' Set.Icc (0:ℝ) 1) :=
              le_csSup hG ⟨t, ht, rfl⟩
            have h2 := h t ht
            rw [abs_sub_comm] at h2
            have h3 := abs_sub_le (condCdf lam T t) (G t) t
            dsimp only
            linarith
        have hgood : ∀ᵐ ξ ∂Q, ∀ K k m : ℕ, k ≤ K + 1 → ∀ᶠ n in atTop,
            |empiricalCdf (Y n ξ) ((k:ℝ)/((K:ℝ)+1)) - condCdf lam T ((k:ℝ)/((K:ℝ)+1))|
              < 1/((m:ℝ)+1) := by
          rw [ae_all_iff]; intro K; rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro m
          by_cases hk : k ≤ K + 1
          · have hkt : (k:ℝ)/((K:ℝ)+1) ∈ Set.Icc (0:ℝ) 1 :=
              ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hk⟩
            filter_upwards [hBC _ hkt (1/((m:ℝ)+1)) (by positivity)
              (by rw [div_le_one (by positivity)]; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])]
              with ξ h _ using h
          · exact Eventually.of_forall (fun ξ h => absurd h hk)
        filter_upwards [hgood] with ξ hξ
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨η, hη, hηF⟩ := hUC (δ/4) (by positivity)
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : (0:ℝ) < δ/4)
        have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (K+2),
            |empiricalCdf (Y n ξ) ((k:ℝ)/((K:ℝ)+1)) - condCdf lam T ((k:ℝ)/((K:ℝ)+1))|
              < 1/((m:ℝ)+1) :=
          (eventually_all_finset _).2 (fun k hk => hξ K k m (by simp at hk; omega))
        obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
        refine ⟨N0, fun n hn => ?_⟩
        have hgrid := hN0 n hn
        have hmono : ∀ t t', t ≤ t' → empiricalCdf (Y n ξ) t ≤ empiricalCdf (Y n ξ) t' := by
          intro t t' htt
          unfold empiricalCdf
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_le_card (fun i hi => by
            simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans htt⟩)
        have hrangeE : ∀ t, 0 ≤ empiricalCdf (Y n ξ) t ∧ empiricalCdf (Y n ξ) t ≤ 1 := by
          intro t; unfold empiricalCdf
          refine ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        have hunif : ∀ t ∈ Set.Icc (0:ℝ) 1,
            |empiricalCdf (Y n ξ) t - condCdf lam T t| ≤ δ/2 := by
          intro t ht
          have hK1 : (0:ℝ) < K + 1 := by positivity
          obtain ⟨x, hx⟩ : ∃ x, x = t * ((K:ℝ)+1) := ⟨_, rfl⟩
          have hx0 : 0 ≤ x := hx ▸ mul_nonneg ht.1 hK1.le
          have hx1 : x ≤ K + 1 := hx ▸ mul_le_of_le_one_left hK1.le ht.2
          have hf1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
          have hf2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
          have hc1 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
          have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
          have hcK : ⌈x⌉₊ ≤ K + 1 := Nat.ceil_le.2 (by exact_mod_cast hx1)
          have hfK : ⌊x⌋₊ ≤ K + 1 := (Nat.floor_le_ceil x).trans hcK
          have htf : ((⌊x⌋₊ : ℕ) : ℝ)/((K:ℝ)+1) ∈ Set.Icc (0:ℝ) 1 :=
            ⟨by positivity, by rw [div_le_one hK1]; exact_mod_cast hfK⟩
          have htc : ((⌈x⌉₊ : ℕ) : ℝ)/((K:ℝ)+1) ∈ Set.Icc (0:ℝ) 1 :=
            ⟨by positivity, by rw [div_le_one hK1]; exact_mod_cast hcK⟩
          have htf1 : ((⌊x⌋₊ : ℕ) : ℝ)/((K:ℝ)+1) ≤ t := by rw [div_le_iff₀ hK1]; linarith
          have htc1 : t ≤ ((⌈x⌉₊ : ℕ) : ℝ)/((K:ℝ)+1) := by rw [le_div_iff₀ hK1]; linarith
          have htf2 : t - ((⌊x⌋₊ : ℕ) : ℝ)/((K:ℝ)+1) < 1/((K:ℝ)+1) := by
            rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hK1]; linarith
          have htc2 : ((⌈x⌉₊ : ℕ) : ℝ)/((K:ℝ)+1) - t < 1/((K:ℝ)+1) := by
            rw [sub_lt_iff_lt_add', div_lt_iff₀ hK1, add_mul, one_div_mul_cancel hK1.ne']; linarith
          have hF1 := hηF t ht _ htc (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          have hF2 := hηF t ht _ htf (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          rw [Real.dist_eq, abs_lt] at hF1 hF2
          have hg1 := hgrid ⌈x⌉₊ (by simp only [Finset.mem_range]; omega)
          have hg2 := hgrid ⌊x⌋₊ (by simp only [Finset.mem_range]; omega)
          rw [abs_lt] at hg1 hg2
          have hm1 := hmono t _ htc1
          have hm2 := hmono _ t htf1
          rw [abs_le]; constructor <;> linarith
        have hbddE : BddAbove ((fun t => |empiricalCdf (Y n ξ) t - t|) '' Set.Icc (0:ℝ) 1) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨t, ht, rfl⟩
          have := hrangeE t
          exact abs_sub_le_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have := hcomp (empiricalCdf (Y n ξ)) (δ/2) hbddE hunif
        rw [Real.dist_eq]
        show |degree (empiricalCdf (Y n ξ)) - degree (condCdf lam T)| < δ
        linarith)
