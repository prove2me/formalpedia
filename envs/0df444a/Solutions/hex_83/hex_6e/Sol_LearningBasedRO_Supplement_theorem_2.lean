-- Prove2me | solution 1 for LearningBasedRO.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:10:07.424456+00:00
-- url     : https://prove2.me/submissions/05a49415-e280-498e-a7e0-380a1104f216

import Mathlib
import Definitions.hex_84.hex_77.Def_LearningBasedRO_Model

open MeasureTheory Filter Topology

namespace LearningBasedRO.Supplement

/-- **Theorem 2 (Asymptotic tightness of tolerance and confidence levels).** Under the same
assumptions as in Theorem 1, conditional on `D₁`:
1. `P(ξ ∈ U) → 1 - ϵ` in probability (with respect to `D₂`) as `n₂ → ∞`;
2. `P_{D₂}(P(ξ ∈ U) ≥ 1 - ϵ | D₁) → 1 - δ` as `n₂ → ∞`.
Hong–Huang–Lam, arXiv:1704.04342v2, Theorem 2, p.10 (proof Appendix EC.1, pp.ec1–ec3).

**Formalization Note** "Conditional on `D₁`" is the section at a fixed realization `d₁` (as in the
base mission's (5)); `n₁` and `d₁` are fixed and only `n₂` grows, with `D₂ ~ P^{n₂}`
(`Measure.pi`). The hypotheses are Theorem 1's at `d₁`: `t d₁` measurable and `t(ξ)`, `ξ ~ P`,
atomless ("continuous"); `0 < ϵ, δ < 1`. Theorem 1's sample-size condition
`n₂ ≥ log δ / log(1 - ϵ)` holds for all large `n₂` and cannot affect a limit, so it is omitted.
Convergence in probability on the changing sample spaces `E^{n₂}` is written out: for every
`γ > 0`, `P^{n₂}(|P(U) - (1 - ϵ)| > γ) → 0`. The coverage `P(U)` is used as a real number. -/
theorem theorem_2_p2o_stage3 {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (n₁ : ℕ) (ϵ δ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (t : (Fin n₁ → E) → E → ℝ) (d₁ : Fin n₁ → E) (ht : Measurable (t d₁))
    (hcont : NullSingletonClass (P.map (t d₁))) :
    (∀ γ : ℝ, 0 < γ →
      Tendsto (fun n₂ : ℕ => (Measure.pi fun _ : Fin n₂ => P)
          {d₂ : Fin n₂ → E | γ < |(P (uncertaintySet t ϵ δ (d₁, d₂))).toReal - (1 - ϵ)|})
        atTop (𝓝 0)) ∧
      Tendsto (fun n₂ : ℕ => (Measure.pi fun _ : Fin n₂ => P)
          {d₂ : Fin n₂ → E | IsContentSet P ϵ (uncertaintySet t ϵ δ (d₁, d₂))})
        atTop (𝓝 (ENNReal.ofReal (1 - δ))) := by
          classical
          have hcount : ∀ (n : ℕ) (B : Set E), MeasurableSet B → ∀ k : ℕ,
              MeasurableSet {d : Fin n → E | (Finset.univ.filter fun i => d i ∈ B).card = k} ∧
              (Measure.pi fun _ : Fin n => P) {d | (Finset.univ.filter fun i => d i ∈ B).card = k}
                = (n.choose k : ENNReal) * P B ^ k * P Bᶜ ^ (n - k) := by
            intro n B hB k
            classical
            have hset : {d : Fin n → E | (Finset.univ.filter fun i => d i ∈ B).card = k}
                = ⋃ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
                    Set.univ.pi (fun i => if i ∈ S then B else Bᶜ) := by
              ext d
              simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_powersetCard, Set.mem_univ_pi,
                exists_prop]
              constructor
              · intro h
                refine ⟨Finset.univ.filter fun i => d i ∈ B, ⟨Finset.subset_univ _, h⟩, fun i => ?_⟩
                by_cases hi : d i ∈ B <;> simp [hi]
              · rintro ⟨S, ⟨_, hS⟩, h⟩
                have : (Finset.univ.filter fun i => d i ∈ B) = S := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have := h i
                  by_cases hi : i ∈ S
                  · rw [if_pos hi] at this; exact ⟨fun _ => hi, fun _ => this⟩
                  · rw [if_neg hi] at this; exact ⟨fun h' => absurd h' this, fun h' => absurd h' hi⟩
                rw [this, hS]
            refine ⟨?_, ?_⟩
            · rw [hset]
              exact Finset.measurableSet_biUnion _ (fun S _ => MeasurableSet.univ_pi (fun i => by
                split_ifs
                · exact hB
                · exact hB.compl))
            · rw [hset, measure_biUnion_finset]
              · have hterm : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
                    (Measure.pi fun _ : Fin n => P) (Set.univ.pi (fun i => if i ∈ S then B else Bᶜ))
                      = P B ^ k * P Bᶜ ^ (n - k) := by
                  intro S hS
                  rw [Finset.mem_powersetCard] at hS
                  rw [Measure.pi_pi]
                  have : ∀ i, P (if i ∈ S then B else Bᶜ) = if i ∈ S then P B else P Bᶜ := by
                    intro i; split_ifs <;> rfl
                  simp only [this]
                  rw [Finset.prod_ite]
                  simp only [Finset.prod_const]
                  congr 2
                  · simp [hS.2]
                  · have : (Finset.univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
                    rw [this, Finset.card_compl, hS.2, Fintype.card_fin]
                rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
              · intro S _ T _ hST
                rw [Function.onFun, Set.disjoint_left]
                intro d hdS hdT
                apply hST
                ext i
                have h1 : d i ∈ (if i ∈ S then B else Bᶜ) := hdS i (Set.mem_univ i)
                have h2 : d i ∈ (if i ∈ T then B else Bᶜ) := hdT i (Set.mem_univ i)
                constructor
                · intro hiS; by_contra hiT; rw [if_pos hiS] at h1; rw [if_neg hiT] at h2; exact h2 h1
                · intro hiT; by_contra hiS; rw [if_pos hiT] at h2; rw [if_neg hiS] at h1; exact h1 h2
              · intro S _
                apply MeasurableSet.univ_pi
                intro i; split_ifs
                · exact hB
                · exact hB.compl
          have hos : ∀ (n : ℕ) (y : Fin n → ℝ) (r : ℕ), 1 ≤ r → r ≤ n → ∀ a : ℝ,
              (orderStat y r ≤ a ↔ r ≤ (Finset.univ.filter fun i => y i ≤ a).card) ∧
              (orderStat y r < a ↔ r ≤ (Finset.univ.filter fun i => y i < a).card) := by
            intro n y r hr1 hrn a
            unfold orderStat
            rw [dif_pos ⟨hr1, hrn⟩]
            have hmono := Tuple.monotone_sort y
            have c1 : (Finset.univ.filter fun i => (y ∘ Tuple.sort y) i ≤ a).card
                = (Finset.univ.filter fun i => y i ≤ a).card :=
              Finset.card_equiv (Tuple.sort y) (by intro i; simp)
            have c2 : (Finset.univ.filter fun i => (y ∘ Tuple.sort y) i < a).card
                = (Finset.univ.filter fun i => y i < a).card :=
              Finset.card_equiv (Tuple.sort y) (by intro i; simp)
            have l1 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := ⟨r - 1, by omega⟩) (a := a) hmono
            have l2 := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := ⟨r - 1, by omega⟩) (a := a) hmono
            rw [c1] at l1
            rw [c2] at l2
            simp only [Function.comp_apply] at l1 l2
            constructor
            · rw [← l1]; omega
            · rw [← l2]; omega
          have hthr0 : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
              ∀ p : ℝ, 0 < p → p < 1 → ∃ a : ℝ, μ (Set.Iic a) = ENNReal.ofReal p ∧
              μ (Set.Iio a) = ENNReal.ofReal p ∧ ∀ x < a, μ (Set.Iic x) < ENNReal.ofReal p := by
            intro μ _ _ p hp0 hp1
            set F := ProbabilityTheory.cdf μ with hF
            have hFm : Monotone F := ProbabilityTheory.monotone_cdf μ
            set S := {x : ℝ | p ≤ F x} with hS
            have hne : S.Nonempty := by
              have := (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hp1)
              obtain ⟨x, hx⟩ := this.exists
              exact ⟨x, le_of_lt hx⟩
            have hbdd : BddBelow S := by
              have := (ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp0)
              obtain ⟨x0, hx0⟩ := this.exists
              refine ⟨x0, fun x hx => ?_⟩
              by_contra h
              have h' : x < x0 := lt_of_not_ge h
              have := hFm h'.le
              have : p ≤ F x := hx
              have : F x0 < p := hx0
              linarith
            set a := sInf S with ha
            have hlt : ∀ x < a, F x < p := by
              intro x hx
              by_contra h
              have h' : p ≤ F x := le_of_not_gt h
              have := csInf_le hbdd (show x ∈ S from h')
              linarith
            have hge : p ≤ F a := by
              have hc := (ProbabilityTheory.cdf μ).right_continuous a
              have hc' : Tendsto F (𝓝[>] a) (𝓝 (F a)) := hc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
              apply ge_of_tendsto hc'
              filter_upwards [self_mem_nhdsWithin] with x hx
              obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne (show sInf S < x from hx)
              exact le_trans hs (hFm hsx.le)
            have hle : F a ≤ p := by
              have h1 : Tendsto F (𝓝[<] a) (𝓝 (Function.leftLim F a)) := hFm.tendsto_leftLim a
              have h2 : Function.leftLim F a ≤ p := by
                apply le_of_tendsto h1
                filter_upwards [self_mem_nhdsWithin] with x hx
                exact (hlt x hx).le
              have h3 : (ProbabilityTheory.cdf μ).measure {a} = ENNReal.ofReal (F a - Function.leftLim F a) :=
                StieltjesFunction.measure_singleton _ a
              rw [ProbabilityTheory.measure_cdf, measure_singleton] at h3
              have h4 : F a - Function.leftLim F a ≤ 0 := by
                have := h3.symm
                rwa [ENNReal.ofReal_eq_zero] at this
              linarith
            have hFa : F a = p := le_antisymm hle hge
            refine ⟨a, ?_, ?_, ?_⟩
            · rw [← ProbabilityTheory.ofReal_cdf, ← hF, hFa]
            · rw [measure_congr Iio_ae_eq_Iic, ← ProbabilityTheory.ofReal_cdf, ← hF, hFa]
            · intro x hx
              rw [← ProbabilityTheory.ofReal_cdf, ← hF]
              exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr (hlt x hx)
          have hsum : ∀ (n : ℕ) (x : ℝ), ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * x^k * (1-x)^(n-k) = 1 := by
            intro n x
            have := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
            simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using this
          have hvar : ∀ (n : ℕ) (x : ℝ), ∑ k ∈ Finset.range (n+1), ((n:ℝ) * x - k)^2 * ((n.choose k : ℝ) * x^k * (1-x)^(n-k)) = n * x * (1 - x) := by
            intro n x
            have := congrArg (Polynomial.eval x) (bernsteinPolynomial.variance ℝ n)
            simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using this
          have hnn : ∀ (n k : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ (n.choose k : ℝ) * x^k * (1-x)^(n-k) := by
            intro n k x h0 h1
            have : 0 ≤ 1 - x := by linarith
            positivity
          have hcheb : ∀ (n : ℕ) (x η : ℝ), 0 ≤ x → x ≤ 1 → 0 < η → 0 < n → ∀ T : Finset ℕ, T ⊆ Finset.range (n+1) →
              (∀ k ∈ T, η * n ≤ |(k:ℝ) - n * x|) →
              ∑ k ∈ T, (n.choose k : ℝ) * x^k * (1-x)^(n-k) ≤ 1 / (n * η^2) := by
            intro n x η h0 h1 hη hn T hT hk
            have hn' : (0:ℝ) < n := by exact_mod_cast hn
            have hpos : 0 < (η * n)^2 := by positivity
            have h1' : ∑ k ∈ T, (n.choose k : ℝ) * x^k * (1-x)^(n-k) ≤
                ∑ k ∈ T, ((n:ℝ) * x - k)^2 / (η * n)^2 * ((n.choose k : ℝ) * x^k * (1-x)^(n-k)) := by
              apply Finset.sum_le_sum
              intro k hkT
              have hb := hnn n k x h0 h1
              have : 1 ≤ ((n:ℝ) * x - k)^2 / (η * n)^2 := by
                rw [le_div_iff₀ hpos, one_mul]
                have := hk k hkT
                have hh : |(k:ℝ) - n * x| ^ 2 = ((n:ℝ) * x - k)^2 := by rw [sq_abs]; ring
                rw [← hh]
                exact pow_le_pow_left₀ (by positivity) this 2
              nlinarith
            have h2 : ∑ k ∈ T, ((n:ℝ) * x - k)^2 / (η * n)^2 * ((n.choose k : ℝ) * x^k * (1-x)^(n-k)) ≤
                ∑ k ∈ Finset.range (n+1), ((n:ℝ) * x - k)^2 / (η * n)^2 * ((n.choose k : ℝ) * x^k * (1-x)^(n-k)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hT
              intro k _ _
              have := hnn n k x h0 h1
              positivity
            have h3 : ∑ k ∈ Finset.range (n+1), ((n:ℝ) * x - k)^2 / (η * n)^2 * ((n.choose k : ℝ) * x^k * (1-x)^(n-k))
                = n * x * (1 - x) / (η * n)^2 := by
              rw [← hvar n x, Finset.sum_div]
              apply Finset.sum_congr rfl; intro k _; ring
            have h4 : n * x * (1 - x) / (η * n)^2 ≤ 1 / (n * η^2) := by
              rw [div_le_div_iff₀ hpos (by positivity)]
              have : x * (1 - x) ≤ 1 := by nlinarith
              have : (n:ℝ) * x * (1 - x) * (n * η^2) ≤ 1 * (η * n)^2 := by
                have e : (n:ℝ) * x * (1 - x) * (n * η^2) = (x * (1-x)) * (η * n)^2 := by ring
                rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              linarith
            linarith
          have hid : ∀ (n l : ℕ) (x : ℝ), l < n → (n.choose l : ℝ) * x^l * (1-x)^(n-l) * ((n - l : ℕ) : ℝ) * x
              = (n.choose (l+1) : ℝ) * x^(l+1) * (1-x)^(n-(l+1)) * ((l:ℝ)+1) * (1-x) := by
            intro n l x hl
            have h1 : (n.choose (l+1) : ℝ) * ((l:ℝ)+1) = (n.choose l : ℝ) * ((n - l : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_succ_right_eq n l
            have h2 : n - l = (n - (l+1)) + 1 := by omega
            have e : (n.choose (l+1) : ℝ) * x^(l+1) * (1-x)^(n-(l+1)) * ((l:ℝ)+1) * (1-x)
                = ((n.choose (l+1) : ℝ) * ((l:ℝ)+1)) * x^(l+1) * (1-x)^(n-(l+1)+1) := by ring
            rw [e, h1, h2]; ring
          have hA : ∀ x : ℝ, 0 < x → x < 1 → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ n, (n:ℝ) * x ≤ k →
              (n.choose k : ℝ) * x^k * (1-x)^(n-k) ≤ ε := by
            intro x hx0 hx1 ε hε
            obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
            have hy : 0 < 1 - x := by linarith
            obtain ⟨N, hN⟩ := exists_nat_gt (2 * (m:ℝ)^2 / (x * (1-x)) + m / x)
            refine ⟨N, fun n hn k hk hxk => ?_⟩
            set b : ℕ → ℝ := fun j => (n.choose j : ℝ) * x^j * (1-x)^(n-j) with hb
            have hnN : (N:ℝ) ≤ n := by exact_mod_cast hn
            have hm0 : (0:ℝ) ≤ m := by positivity
            have hxy : 0 < x * (1-x) := by positivity
            have t1 : 0 ≤ 2 * (m:ℝ)^2 / (x * (1-x)) := by positivity
            have t2 : 0 ≤ (m:ℝ) / x := by positivity
            have hnx : (m:ℝ) < n * x := by
              have : (m:ℝ)/x < n := by linarith
              rwa [div_lt_iff₀ hx0] at this
            have hnxy : 2 * (m:ℝ)^2 < n * (x * (1-x)) := by
              have : 2 * (m:ℝ)^2 / (x * (1-x)) < n := by linarith
              rwa [div_lt_iff₀ hxy] at this
            have hnpos : (0:ℝ) < n := by
              linarith
            set c : ℝ := m / (n * x * (1-x)) with hc
            have hcn : c * (n * x * (1-x)) = m := by
              rw [hc]; field_simp
            have hc0 : 0 ≤ c := by positivity
            have hmc : (m:ℝ) * c ≤ 1/2 := by
              have : (m:ℝ) * c * (n * x * (1-x)) ≤ 1/2 * (n * x * (1-x)) := by
                rw [mul_assoc, hcn]; linarith
              exact le_of_mul_le_mul_right this (by positivity)
            have hc1 : c ≤ 1 := by
              rcases Nat.eq_zero_or_pos m with h | h
              · rw [hc, h]; simp
              · have : (1:ℝ) ≤ m := by exact_mod_cast h
                have := mul_le_mul_of_nonneg_right this hc0
                linarith
            have hkm : m ≤ k := by
              have : (m:ℝ) < k := by linarith
              exact_mod_cast this.le
            have step : ∀ l : ℕ, l < k → (k:ℝ) - m ≤ l → (1 - c) * b (l+1) ≤ b l := by
              intro l hlk hkl
              have hln : l < n := by omega
              have hid' := hid n l x hln
              have hnl : ((n - l : ℕ) : ℝ) = n - l := by push_cast [Nat.cast_sub hln.le]; ring
              rw [hnl] at hid'
              have hb1 : 0 ≤ b (l+1) := hnn n (l+1) x hx0.le hx1.le
              have hpos : 0 < ((n:ℝ) - l) * x := by
                have : (l:ℝ) < n := by exact_mod_cast hln
                exact mul_pos (by linarith) hx0
              have hnl2 : (n:ℝ) - l ≤ n * (1-x) + m := by
                have : (n:ℝ) * x ≤ k := hxk
                linarith
              have h1c : 0 ≤ 1 - c := by linarith
              have key : (1 - c) * (((n:ℝ) - l) * x) ≤ ((l:ℝ)+1) * (1-x) := by
                have e1 : (1 - c) * (((n:ℝ) - l) * x) ≤ (1 - c) * ((n * (1-x) + m) * x) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnl2 hx0.le) h1c
                have e2 : (1 - c) * ((n * (1-x) + m) * x) = n * x * (1-x) + m * x - c * (n * x * (1-x)) - c * m * x := by ring
                rw [hcn] at e2
                have e3 : 0 ≤ c * m * x := by positivity
                have e4 : (n:ℝ) * x - m ≤ (l:ℝ) + 1 := by linarith
                have e5 : ((n:ℝ) * x - m) * (1-x) ≤ ((l:ℝ) + 1) * (1-x) := mul_le_mul_of_nonneg_right e4 hy.le
                have e6 : ((n:ℝ) * x - m) * (1-x) = n * x * (1-x) + m * x - m := by ring
                linarith
              have : (1 - c) * b (l+1) * (((n:ℝ) - l) * x) ≤ b l * (((n:ℝ) - l) * x) := by
                have h3 : b l * (((n:ℝ) - l) * x) = b (l+1) * (((l:ℝ)+1) * (1-x)) := by
                  rw [hb]; simp only; linear_combination hid'
                rw [h3]
                have := mul_le_mul_of_nonneg_left key hb1
                have e : (1 - c) * b (l+1) * (((n:ℝ) - l) * x) = b (l+1) * ((1 - c) * (((n:ℝ) - l) * x)) := by ring
                rw [e]; exact this
              exact le_of_mul_le_mul_right this hpos
            have ind : ∀ d : ℕ, d ≤ m → (1 - d * c) * b k ≤ b (k - d) := by
              intro d
              induction d with
              | zero => intro _; simp
              | succ d ih =>
                intro hd
                have ih' := ih (by omega)
                have hst := step (k - (d+1)) (by omega) (by
                  have : ((k - (d+1) : ℕ) : ℝ) = k - (d+1) := by push_cast [Nat.cast_sub (show d+1 ≤ k by omega)]; ring
                  rw [this]
                  have : ((d:ℝ) + 1) ≤ m := by exact_mod_cast hd
                  linarith)
                have e : k - (d+1) + 1 = k - d := by omega
                rw [e] at hst
                have hbk : 0 ≤ b k := hnn n k x hx0.le hx1.le
                have hdc : (d:ℝ) * c ≤ 1 := by
                  have : (d:ℝ) ≤ m := by exact_mod_cast (show d ≤ m by omega)
                  have := mul_le_mul_of_nonneg_right this hc0
                  linarith
                push_cast
                have : (1 - c) * ((1 - d * c) * b k) ≤ (1 - c) * b (k - d) :=
                  mul_le_mul_of_nonneg_left ih' (by linarith)
                have e : (1 - c) * ((1 - d * c) * b k) = (1 - (d+1) * c) * b k + d * (c * c * b k) := by ring
                have : 0 ≤ (d:ℝ) * (c * c * b k) := by positivity
                linarith
            have hbk : 0 ≤ b k := hnn n k x hx0.le hx1.le
            have half : ∀ j ∈ Finset.Icc (k - m) k, (1/2) * b k ≤ b j := by
              intro j hj
              rw [Finset.mem_Icc] at hj
              have hind := ind (k - j) (by omega)
              have e : k - (k - j) = j := by omega
              rw [e] at hind
              have hkj : ((k - j : ℕ) : ℝ) * c ≤ m * c := by
                apply mul_le_mul_of_nonneg_right _ hc0
                exact_mod_cast (show k - j ≤ m by omega)
              have h3 : (1/2) * b k ≤ (1 - ((k - j : ℕ) : ℝ) * c) * b k :=
                mul_le_mul_of_nonneg_right (by linarith) hbk
              linarith
            have hsumle : ∑ j ∈ Finset.Icc (k - m) k, b j ≤ 1 := by
              rw [← hsum n x]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
              · intro j _ _; exact hnn n j x hx0.le hx1.le
            have hcard : (Finset.Icc (k - m) k).card = m + 1 := by rw [Nat.card_Icc]; omega
            have hlow : ((m:ℝ) + 1) * ((1/2) * b k) ≤ ∑ j ∈ Finset.Icc (k - m) k, b j := by
              have := Finset.card_nsmul_le_sum (Finset.Icc (k - m) k) b ((1/2) * b k) half
              rw [hcard, nsmul_eq_mul] at this
              push_cast at this
              exact this
            have h2 : 2 < ((m:ℝ) + 1) * ε := by
              rw [div_lt_iff₀ hε] at hm
              linarith
            show b k ≤ ε
            have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
            have : ((m:ℝ) + 1) * b k ≤ ((m:ℝ) + 1) * ε := by linarith
            exact le_of_mul_le_mul_left this hm1
          have hmax : ∀ x : ℝ, 0 < x → x < 1 → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ n,
              (n.choose k : ℝ) * x^k * (1-x)^(n-k) ≤ ε := by
            intro x hx0 hx1 ε hε
            obtain ⟨N1, hN1⟩ := hA x hx0 hx1 ε hε
            obtain ⟨N2, hN2⟩ := hA (1-x) (by linarith) (by linarith) ε hε
            refine ⟨max N1 N2, fun n hn k hk => ?_⟩
            by_cases h : (n:ℝ) * x ≤ k
            · exact hN1 n (le_of_max_le_left hn) k hk h
            · have h' : (k:ℝ) < n * x := lt_of_not_ge h
              have := hN2 n (le_of_max_le_right hn) (n - k) (Nat.sub_le n k) (by
                rw [Nat.cast_sub hk]; linarith)
              have e1 : n.choose (n - k) = n.choose k := Nat.choose_symm hk
              have e2 : n - (n - k) = k := Nat.sub_sub_self hk
              have e3 : (1:ℝ) - (1 - x) = x := sub_sub_cancel 1 x
              rw [e1, e2, e3] at this
              calc (n.choose k : ℝ) * x^k * (1-x)^(n-k) = (n.choose k : ℝ) * (1-x)^(n-k) * x^k := by ring
                _ ≤ ε := this
          have hcnt2 : ∀ (n : ℕ) (B : Set E), MeasurableSet B → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
              P B = ENNReal.ofReal x → ∀ T : Finset ℕ,
              (Measure.pi fun _ : Fin n => P) {d | (Finset.univ.filter fun i => d i ∈ B).card ∈ T}
                = ENNReal.ofReal (∑ k ∈ T, (n.choose k : ℝ) * x^k * (1-x)^(n-k)) := by
            intro n B hB x hx0 hx1 hPB T
            have hset : {d : Fin n → E | (Finset.univ.filter fun i => d i ∈ B).card ∈ T}
                = ⋃ k ∈ T, {d | (Finset.univ.filter fun i => d i ∈ B).card = k} := by
              ext d; simp
            have hPBc : P Bᶜ = ENNReal.ofReal (1 - x) := by
              rw [prob_compl_eq_one_sub hB, hPB, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hx0]
            rw [hset, measure_biUnion_finset, ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn n k x hx0 hx1)]
            · apply Finset.sum_congr rfl
              intro k _
              have h1x : 0 ≤ 1 - x := by linarith
              rw [(hcount n B hB k).2, hPB, hPBc, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx0, ENNReal.ofReal_pow h1x,
                ENNReal.ofReal_natCast]
            · intro k _ l _ hkl
              rw [Function.onFun, Set.disjoint_left]
              intro d h1 h2
              simp only [Set.mem_setOf_eq] at h1 h2
              exact hkl (h1.symm.trans h2)
            · intro k _; exact (hcount n B hB k).1
          have hcardle : ∀ (n : ℕ) (d : Fin n → E) (B : Set E),
              (Finset.univ.filter fun i => d i ∈ B).card ≤ n := by
            intro n d B
            calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
              _ = n := by rw [Finset.card_univ, Fintype.card_fin]
          set μ := P.map (t d₁) with hμ
          have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map ht.aemeasurable
          have : NullSingletonClass μ := hcont
          have hthr := hthr0 μ
          have hPU : ∀ (n : ℕ) (d₂ : Fin n → E), P (uncertaintySet t ϵ δ (d₁, d₂))
              = μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ))) := by
            intro n d₂; rw [hμ, Measure.map_apply ht measurableSet_Iic]; rfl
          have hPIic : ∀ a, P (t d₁ ⁻¹' Set.Iic a) = μ (Set.Iic a) := fun a => by
            rw [hμ, Measure.map_apply ht measurableSet_Iic]
          have hPIio : ∀ a, P (t d₁ ⁻¹' Set.Iio a) = μ (Set.Iio a) := fun a => by
            rw [hμ, Measure.map_apply ht measurableSet_Iio]
          set p := 1 - ϵ with hp
          have hp0 : 0 < p := by linarith
          have hp1 : p < 1 := by linarith
          have hbt : ∀ n k, binomTerm n ϵ k = (n.choose k : ℝ) * p^k * (1-p)^(n-k) := by
            intro n k; unfold binomTerm; rw [hp, sub_sub_cancel]
          have hpow : ∀ᶠ n : ℕ in atTop, p ^ n ≤ δ :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).eventually (ge_mem_nhds hδ0)
          have hev : ∀ η > 0, ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ iStar n ϵ δ ∧ iStar n ϵ δ ≤ n ∧
              1 - δ ≤ ∑ k ∈ Finset.range (iStar n ϵ δ), (n.choose k : ℝ) * p^k * (1-p)^(n-k) ∧
              ∑ k ∈ Finset.range (iStar n ϵ δ - 1), (n.choose k : ℝ) * p^k * (1-p)^(n-k) < 1 - δ ∧
              ((iStar n ϵ δ : ℕ) : ℝ) - 1 < n * (p + η) ∧ n * (p - η) < ((iStar n ϵ δ : ℕ) : ℝ) := by
            intro η hη
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / (δ * η^2) + 1 / ((1 - δ) * η^2))
            filter_upwards [hpow, eventually_ge_atTop (N + 1)] with n hpn hnN
            have hn1 : 1 ≤ n := by omega
            have hnR : (N:ℝ) + 1 ≤ n := by exact_mod_cast hnN
            have hδη : 0 < δ * η^2 := by positivity
            have h1δ : 0 < 1 - δ := by linarith
            have hδη' : 0 < (1 - δ) * η^2 := by positivity
            have b1 : 0 ≤ 1 / (δ * η^2) := by positivity
            have b2 : 0 ≤ 1 / ((1-δ) * η^2) := by positivity
            have hnpos : (0:ℝ) < n := by linarith
            have hc1 : 1 / (n * η^2) < δ := by
              have : 1 / (δ * η^2) < n := by linarith
              rw [div_lt_iff₀ hδη] at this
              rw [div_lt_iff₀ (by positivity)]; linarith
            have hc2 : 1 / (n * η^2) < 1 - δ := by
              have : 1 / ((1-δ) * η^2) < n := by linarith
              rw [div_lt_iff₀ hδη'] at this
              rw [div_lt_iff₀ (by positivity)]; linarith
            have hnmem : n ∈ iStarSet n ϵ δ := by
              refine ⟨hn1, le_rfl, ?_⟩
              have h1 := hsum n p
              rw [Finset.sum_range_succ] at h1
              simp only [hbt]
              have : (n.choose n : ℝ) * p^n * (1-p)^(n-n) = p^n := by simp
              linarith
            have hne : (iStarSet n ϵ δ).Nonempty := ⟨n, hnmem⟩
            have hrmem : iStar n ϵ δ ∈ iStarSet n ϵ δ := Nat.sInf_mem hne
            obtain ⟨hr1, hrn, hrs⟩ := hrmem
            simp only [hbt] at hrs
            have hrprev : ∑ k ∈ Finset.range (iStar n ϵ δ - 1), (n.choose k : ℝ) * p^k * (1-p)^(n-k)
                < 1 - δ := by
              rcases Nat.eq_zero_or_pos (iStar n ϵ δ - 1) with h0 | h0
              · rw [h0, Finset.sum_range_zero]; linarith
              · have hnot : iStar n ϵ δ - 1 ∉ iStarSet n ϵ δ :=
                  Nat.notMem_of_lt_sInf (Nat.sub_lt (lt_of_lt_of_le zero_lt_one hr1) zero_lt_one)
                have : ¬ (1 - δ ≤ ∑ k ∈ Finset.range (iStar n ϵ δ - 1), binomTerm n ϵ k) :=
                  fun h => hnot ⟨h0, le_trans (Nat.sub_le _ _) hrn, h⟩
                simp only [hbt] at this
                exact lt_of_not_ge this
            refine ⟨hn1, hr1, hrn, hrs, hrprev, ?_, ?_⟩
            · by_contra hcon
              have hcon' : (n:ℝ) * (p + η) ≤ ((iStar n ϵ δ : ℕ) : ℝ) - 1 := le_of_not_gt hcon
              have hsplit := Finset.sum_range_add_sum_Ico
                (fun k => (n.choose k : ℝ) * p^k * (1-p)^(n-k)) (show iStar n ϵ δ - 1 ≤ n + 1 by omega)
              rw [hsum n p] at hsplit
              have hnη : 0 ≤ (n:ℝ) * η := by positivity
              have hT := hcheb n p η hp0.le hp1.le hη (by omega) (Finset.Ico (iStar n ϵ δ - 1) (n+1))
                (by intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega) (by
                intro k hk
                rw [Finset.mem_Ico] at hk
                have : ((iStar n ϵ δ - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.1
                rw [Nat.cast_sub hr1] at this
                push_cast at this
                rw [abs_of_nonneg (by linarith)]
                linarith)
              linarith
            · by_contra hcon
              have hcon' : ((iStar n ϵ δ : ℕ) : ℝ) ≤ n * (p - η) := le_of_not_gt hcon
              have hnη : 0 ≤ (n:ℝ) * η := by positivity
              have hT := hcheb n p η hp0.le hp1.le hη (by omega) (Finset.range (iStar n ϵ δ))
                (by intro k hk; simp only [Finset.mem_range] at hk ⊢; omega) (by
                intro k hk
                rw [Finset.mem_range] at hk
                have : (k:ℝ) + 1 ≤ iStar n ϵ δ := by exact_mod_cast hk
                rw [abs_of_nonpos (by linarith)]
                linarith)
              linarith
          obtain ⟨a₀, ha₀1, ha₀2, ha₀3⟩ := hthr p hp0 hp1
          have hB₀ : MeasurableSet (t d₁ ⁻¹' Set.Iio a₀) := ht measurableSet_Iio
          have hPB₀ : P (t d₁ ⁻¹' Set.Iio a₀) = ENNReal.ofReal p := by rw [hPIio, ha₀2]
          constructor
          · intro γ hγ
            have hbound : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n * (γ/2)^2))) atTop (𝓝 0) := by
              rw [← ENNReal.ofReal_zero]
              apply ENNReal.tendsto_ofReal
              have := tendsto_const_div_atTop_nhds_zero_nat (1 / (γ/2)^2)
              refine this.congr (fun n => ?_)
              rw [div_div, mul_comm]
            have hfU : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P) {d₂ : Fin n → E |
                p + γ < (μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ)))).toReal})
                atTop (𝓝 0) := by
              apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
                (Eventually.of_forall fun n => zero_le)
              filter_upwards [hev (γ/2) (by positivity)] with n hn
              obtain ⟨hn1, hr1, hrn, hrs, hrprev, hup, hlo⟩ := hn
              by_cases hpg : p + γ < 1
              · obtain ⟨a, ha1, ha2, ha3⟩ := hthr (p + γ) (by linarith) hpg
                have hB : MeasurableSet (t d₁ ⁻¹' Set.Iic a) := ht measurableSet_Iic
                have hPB : P (t d₁ ⁻¹' Set.Iic a) = ENNReal.ofReal (p + γ) := by rw [hPIic, ha1]
                calc _ ≤ (Measure.pi fun _ : Fin n => P) {d | (Finset.univ.filter fun i =>
                        d i ∈ t d₁ ⁻¹' Set.Iic a).card ∈ Finset.range (iStar n ϵ δ)} := by
                      apply measure_mono
                      intro d₂ hd
                      simp only [Set.mem_setOf_eq, Finset.mem_range] at hd ⊢
                      have hos' := (hos n (fun i => t d₁ (d₂ i)) (iStar n ϵ δ) hr1 hrn a).1
                      have hfeq : (Finset.univ.filter fun i => t d₁ (d₂ i) ≤ a)
                          = (Finset.univ.filter fun i => d₂ i ∈ t d₁ ⁻¹' Set.Iic a) := by ext i; simp
                      rw [hfeq] at hos'
                      by_contra hc
                      have hle := hos'.mpr (le_of_not_gt hc)
                      have h2 : μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ)))
                          ≤ ENNReal.ofReal (p + γ) := ha1 ▸ measure_mono (Set.Iic_subset_Iic.mpr hle)
                      have := ENNReal.toReal_le_of_le_ofReal (by linarith) h2
                      linarith
                  _ = ENNReal.ofReal (∑ k ∈ Finset.range (iStar n ϵ δ),
                        (n.choose k : ℝ) * (p+γ)^k * (1-(p+γ))^(n-k)) :=
                      hcnt2 n _ hB (p+γ) (by linarith) hpg.le hPB _
                  _ ≤ ENNReal.ofReal (1 / (n * (γ/2)^2)) := by
                      apply ENNReal.ofReal_le_ofReal
                      apply hcheb n (p+γ) (γ/2) (by linarith) hpg.le (by positivity) (by omega)
                      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
                      · intro k hk
                        rw [Finset.mem_range] at hk
                        have : (k:ℝ) + 1 ≤ iStar n ϵ δ := by exact_mod_cast hk
                        have hnγ : 0 ≤ (n:ℝ) * γ := by positivity
                        rw [abs_of_nonpos (by linarith)]
                        linarith
              · have hempty : {d₂ : Fin n → E |
                    p + γ < (μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ)))).toReal} = ∅ := by
                  ext d₂
                  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
                  have : (μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ)))).toReal ≤ 1 := by
                    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
                    rw [ENNReal.ofReal_one]; exact prob_le_one
                  linarith
                rw [hempty, measure_empty]; exact zero_le
            have hfL : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P) {d₂ : Fin n → E |
                (μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ)))).toReal < p - γ})
                atTop (𝓝 0) := by
              apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
                (Eventually.of_forall fun n => zero_le)
              filter_upwards [hev (γ/2) (by positivity)] with n hn
              obtain ⟨hn1, hr1, hrn, hrs, hrprev, hup, hlo⟩ := hn
              by_cases hpg : 0 < p - γ
              · obtain ⟨a, ha1, ha2, ha3⟩ := hthr (p - γ) hpg (by linarith)
                have hB : MeasurableSet (t d₁ ⁻¹' Set.Iio a) := ht measurableSet_Iio
                have hPB : P (t d₁ ⁻¹' Set.Iio a) = ENNReal.ofReal (p - γ) := by rw [hPIio, ha2]
                calc _ ≤ (Measure.pi fun _ : Fin n => P) {d | (Finset.univ.filter fun i =>
                        d i ∈ t d₁ ⁻¹' Set.Iio a).card ∈ Finset.Ico (iStar n ϵ δ) (n+1)} := by
                      apply measure_mono
                      intro d₂ hd
                      simp only [Set.mem_setOf_eq, Finset.mem_Ico] at hd ⊢
                      have hos' := (hos n (fun i => t d₁ (d₂ i)) (iStar n ϵ δ) hr1 hrn a).2
                      have hfeq : (Finset.univ.filter fun i => t d₁ (d₂ i) < a)
                          = (Finset.univ.filter fun i => d₂ i ∈ t d₁ ⁻¹' Set.Iio a) := by ext i; simp
                      rw [hfeq] at hos'
                      refine ⟨hos'.mp ?_, Nat.lt_succ_of_le (hcardle n d₂ _)⟩
                      by_contra hc
                      have hle : a ≤ orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ) := le_of_not_gt hc
                      have h2 : ENNReal.ofReal (p - γ)
                          ≤ μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ))) :=
                        ha1 ▸ measure_mono (Set.Iic_subset_Iic.mpr hle)
                      have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h2
                      linarith
                  _ = ENNReal.ofReal (∑ k ∈ Finset.Ico (iStar n ϵ δ) (n+1),
                        (n.choose k : ℝ) * (p-γ)^k * (1-(p-γ))^(n-k)) :=
                      hcnt2 n _ hB (p-γ) hpg.le (by linarith) hPB _
                  _ ≤ ENNReal.ofReal (1 / (n * (γ/2)^2)) := by
                      apply ENNReal.ofReal_le_ofReal
                      apply hcheb n (p-γ) (γ/2) hpg.le (by linarith) (by positivity) (by omega)
                      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
                      · intro k hk
                        rw [Finset.mem_Ico] at hk
                        have : ((iStar n ϵ δ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.1
                        have hnγ : 0 ≤ (n:ℝ) * γ := by positivity
                        rw [abs_of_nonneg (by linarith)]
                        linarith
              · have hempty : {d₂ : Fin n → E |
                    (μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ)))).toReal < p - γ} = ∅ := by
                  ext d₂
                  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
                  have : 0 ≤ (μ (Set.Iic (orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ)))).toReal :=
                    ENNReal.toReal_nonneg
                  linarith
                rw [hempty, measure_empty]; exact zero_le
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using hfU.add hfL) (fun n => zero_le)
            intro n
            refine le_trans (measure_mono ?_) (measure_union_le _ _)
            intro d₂ hd
            simp only [Set.mem_setOf_eq, Set.mem_union] at hd ⊢
            rw [hPU] at hd
            rcases lt_abs.mp hd with h | h
            · left; linarith
            · right; linarith
          · have heq : ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n => P)
                {d₂ : Fin n → E | IsContentSet P ϵ (uncertaintySet t ϵ δ (d₁, d₂))}
                = ENNReal.ofReal (∑ k ∈ Finset.range (iStar n ϵ δ), (n.choose k : ℝ) * p^k * (1-p)^(n-k)) := by
              filter_upwards [hev 1 one_pos] with n hn
              obtain ⟨hn1, hr1, hrn, -, -, -, -⟩ := hn
              rw [← hcnt2 n _ hB₀ p hp0.le hp1.le hPB₀]
              congr 1
              ext d₂
              simp only [Set.mem_setOf_eq, IsContentSet, Finset.mem_range]
              rw [hPU, ← hp]
              have hos' := (hos n (fun i => t d₁ (d₂ i)) (iStar n ϵ δ) hr1 hrn a₀).2
              have hfeq : (Finset.univ.filter fun i => t d₁ (d₂ i) < a₀)
                  = (Finset.univ.filter fun i => d₂ i ∈ t d₁ ⁻¹' Set.Iio a₀) := by ext i; simp
              rw [hfeq] at hos'
              constructor
              · intro h
                by_contra hc
                have hc' := hos'.mpr (le_of_not_gt hc)
                exact absurd h (not_le.mpr (ha₀3 _ hc'))
              · intro h
                have hc : ¬ orderStat (fun i => t d₁ (d₂ i)) (iStar n ϵ δ) < a₀ :=
                  fun hc => absurd (hos'.mp hc) (not_le.mpr h)
                rw [← ha₀1]
                exact measure_mono (Set.Iic_subset_Iic.mpr (le_of_not_gt hc))
            refine (ENNReal.tendsto_ofReal ?_).congr' (heq.mono fun n hn => hn.symm)
            rw [tendsto_order]
            constructor
            · intro a ha
              filter_upwards [hev 1 one_pos] with n hn
              exact lt_of_lt_of_le ha hn.2.2.2.1
            · intro a ha
              obtain ⟨N, hN⟩ := hmax p hp0 hp1 ((a - (1-δ))/2) (by linarith)
              filter_upwards [hev 1 one_pos, eventually_ge_atTop N] with n hn hnN
              obtain ⟨hn1, hr1, hrn, hrs, hrprev, -, -⟩ := hn
              have e : iStar n ϵ δ = (iStar n ϵ δ - 1) + 1 := by omega
              rw [e, Finset.sum_range_succ]
              have := hN n hnN (iStar n ϵ δ - 1) (by omega)
              linarith

end LearningBasedRO.Supplement

theorem solution : type_of% @LearningBasedRO.Supplement.theorem_2_p2o_stage3 := @LearningBasedRO.Supplement.theorem_2_p2o_stage3
