-- Prove2me | solution 1 for XOSMax.Supplement.claim_7
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:51:39.387891+00:00
-- url     : https://prove2.me/submissions/2c893301-d4a3-47c6-9bf1-e53f292baabb

import Mathlib

namespace XOSMax.Supplement

/-- **Claim 7.** Under the paper's lower bound on `ρ = εn / log n`, independent uniform
`m`-subsets, with `m = ⌈2|X*|/ρ⌉`, contain a subset of `X*` with probability at least `1/2`
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Claim 7, p.4).

**Formalization Note** Independent uniform samples are encoded by counting all sequences of
`T = ⌈n^(1/ε+1)⌉` subsets of cardinality `m`. The conclusion `2·good ≥ all` is exactly the
probability lower bound and avoids division by the sample-space cardinality. `Real.log` is the
paper's natural logarithm. -/
theorem claim_7_p2o_stage3 {E : Type} [Fintype E] [DecidableEq E] (ε ρ : ℝ) (hε : 0 < ε)
    (hρ : ρ = ε * Fintype.card E / Real.log (Fintype.card E))
    (hρmin : 2 * Real.exp 1 / (Real.exp 1 - 2) ≤ ρ)
    (Xstar : Finset E) (hXstar : 2 ≤ Xstar.card) :
    let m := Nat.ceil (2 * (Xstar.card : ℝ) / ρ)
    let T := Nat.ceil (Real.rpow (Fintype.card E) (1 / ε + 1))
    2 * Set.ncard {samples : Fin T → Finset E |
          (∀ j, (samples j).card = m) ∧ ∃ j, samples j ⊆ Xstar} ≥
      Set.ncard {samples : Fin T → Finset E | ∀ j, (samples j).card = m} := by
        intro m T
        set n := Fintype.card E with hn_def
        set k := Xstar.card with hk_def
        have hkn : k ≤ n := Finset.card_le_univ _
        have he1 := Real.exp_one_gt_d9
        have he2 := Real.exp_one_lt_d9
        have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hXstar.trans hkn
        have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hXstar
        have hlog : 0 < Real.log n := Real.log_pos (by linarith)
        have hρmin' : 2 * Real.exp 1 ≤ ρ * (Real.exp 1 - 2) := by
          rwa [div_le_iff₀ (by linarith)] at hρmin
        have hρpos : 0 < ρ := by nlinarith
        have hρ2 : 2 < ρ := by nlinarith
        have hq0 : 0 < 2 * (k:ℝ) / ρ := by positivity
        have hmlt : (m:ℝ) < 2 * k / ρ + 1 := Nat.ceil_lt_add_one hq0.le
        have hmge : 2 * (k:ℝ) / ρ ≤ m := Nat.le_ceil _
        have hmk : m ≤ k := by
          apply Nat.ceil_le.mpr
          rw [div_le_iff₀ hρpos]; nlinarith
        have hm1 : 1 ≤ m := by
          have : (0:ℝ) < m := lt_of_lt_of_le hq0 hmge
          exact_mod_cast this
        -- N and K
        set N := n.choose m with hN
        set K := k.choose m with hK
        have hKN : K ≤ N := Nat.choose_le_choose _ hkn
        have hNpos : 0 < N := Nat.choose_pos (hmk.trans hkn)
        have hT1 : 1 ≤ T := by
          apply Nat.one_le_iff_ne_zero.mpr
          intro h0
          have := Nat.ceil_eq_zero.mp h0
          have : 0 < Real.rpow (n:ℝ) (1 / ε + 1) := Real.rpow_pos_of_pos (by linarith) _
          linarith
        have hKT : (N:ℝ) ≤ K * T := by
          have hnpos : (0:ℝ) < n := by linarith
          have hkpos : (0:ℝ) < k := by linarith
          have ha : ((k + 1 - m : ℕ) : ℝ) = k + 1 - m := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          set a : ℕ := k + 1 - m with ha_def
          have ha1 : (1:ℝ) ≤ a := by rw [ha]; have : (m:ℝ) ≤ k := by exact_mod_cast hmk
                                     linarith
          have hea : 2 * (k:ℝ) ≤ Real.exp 1 * a := by
            rw [ha]
            have h1 : (m:ℝ) - 1 < 2 * k / ρ := by linarith
            have h2 : ((m:ℝ) - 1) * ρ < 2 * k := by rwa [lt_div_iff₀ hρpos] at h1
            have h3 : 2 * (k:ℝ) * ρ ≤ Real.exp 1 * (k + 1 - m) * ρ := by
              have := mul_le_mul_of_nonneg_left hρmin' hkpos.le
              have := mul_lt_mul_of_pos_left h2 (Real.exp_pos 1)
              linarith
            exact le_of_mul_le_mul_right h3 hρpos
          have hapos : (0:ℝ) < a := by linarith
          have hrp : Real.rpow (n:ℝ) (1 / ε + 1) = n * Real.exp (n / ρ) := by
            change (n:ℝ) ^ (1 / ε + 1) = _
            rw [Real.rpow_add hnpos, Real.rpow_one, Real.rpow_def_of_pos hnpos, mul_comm]
            congr 2
            rw [hρ]; field_simp
          have hkey : (n:ℝ) ^ m ≤ (a:ℝ) ^ m * (n * Real.exp (n / ρ)) := by
            set L := Real.log ((n:ℝ) / a) with hL_def
            have hy : 0 < (n:ℝ) / (Real.exp 1 * a) := by positivity
            have hL : L ≤ n / (2 * k) := by
              have h1 : (n:ℝ) / a = Real.exp 1 * ((n:ℝ) / (Real.exp 1 * a)) := by
                field_simp
              have h2 : L = 1 + Real.log ((n:ℝ) / (Real.exp 1 * a)) := by
                rw [hL_def, h1, Real.log_mul (by positivity) hy.ne', Real.log_exp]
              have h3 := Real.log_le_sub_one_of_pos hy
              have h4 : (n:ℝ) / (Real.exp 1 * a) ≤ n / (2 * k) :=
                div_le_div_of_nonneg_left hnpos.le (by positivity) hea
              linarith
            have hmL : ((m - 1 : ℕ) : ℝ) * L ≤ n / ρ := by
              rw [Nat.cast_sub hm1]; push_cast
              rcases le_or_gt 0 L with hL0 | hL0
              · have h1 : ((m:ℝ) - 1) * L ≤ (2 * k / ρ) * L :=
                  mul_le_mul_of_nonneg_right (by linarith) hL0
                have h2 : (2 * k / ρ) * L ≤ (2 * k / ρ) * (n / (2 * k)) :=
                  mul_le_mul_of_nonneg_left hL (by positivity)
                have h3 : (2 * (k:ℝ) / ρ) * (n / (2 * k)) = n / ρ := by field_simp
                linarith
              · have : (1:ℝ) ≤ m := by exact_mod_cast hm1
                have : ((m:ℝ) - 1) * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hL0.le
                have : 0 ≤ (n:ℝ) / ρ := by positivity
                linarith
            have hpow : ((n:ℝ) / a) ^ (m - 1) ≤ Real.exp (n / ρ) := by
              rw [← Real.exp_log (show (0:ℝ) < n / a by positivity), ← Real.exp_nat_mul]
              exact Real.exp_le_exp.mpr hmL
            have hna : (n:ℝ) / a ≤ n := div_le_self hnpos.le ha1
            have hfin : ((n:ℝ) / a) ^ m ≤ n * Real.exp (n / ρ) := by
              have : m = (m - 1) + 1 := by omega
              rw [this, pow_succ]
              rw [mul_comm (n:ℝ)]
              exact mul_le_mul hpow hna (by positivity) (by positivity)
            rw [div_pow, div_le_iff₀ (by positivity)] at hfin
            linarith
          have hdN : (m.factorial : ℝ) * N ≤ (n:ℝ) ^ m := by
            have := Nat.descFactorial_le_pow n m
            rw [Nat.descFactorial_eq_factorial_mul_choose] at this
            exact_mod_cast this
          have hdK : (a:ℝ) ^ m ≤ m.factorial * K := by
            have := Nat.pow_sub_le_descFactorial k m
            rw [Nat.descFactorial_eq_factorial_mul_choose] at this
            exact_mod_cast this
          have hTge : n * Real.exp (n / ρ) ≤ (T:ℝ) := by
            rw [← hrp]; exact Nat.le_ceil _
          have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
          have hK0 : (0:ℝ) ≤ K := by positivity
          have h5 : (a:ℝ) ^ m * (n * Real.exp (n / ρ)) ≤ (m.factorial * K) * T :=
            mul_le_mul hdK hTge (by positivity) (by positivity)
          have h6 : (m.factorial : ℝ) * N ≤ m.factorial * (K * T) := by
            rw [← mul_assoc]; linarith
          exact le_of_mul_le_mul_left h6 hf
        -- probability inequality
        have hprob : 2 * (N - K) ^ T ≤ N ^ T := by
          have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
          set x : ℝ := (K:ℝ) / N with hx
          have hx0 : 0 ≤ x := by positivity
          have hx1 : x ≤ 1 := by rw [hx, div_le_one hNr]; exact_mod_cast hKN
          have hTx : 1 ≤ (T:ℝ) * x := by
            rw [hx, mul_div_assoc', le_div_iff₀ hNr]; linarith
          have hb : 1 + (T:ℝ) * x ≤ (1 + x) ^ T := one_add_mul_le_pow (by linarith) T
          have hc : ((1 - x) * (1 + x)) ^ T ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
          rw [mul_pow] at hc
          have hd : 2 * (1 - x) ^ T ≤ 1 := by
            have : 0 ≤ (1 - x) ^ T := pow_nonneg (by linarith) _
            nlinarith
          have he : (1 - x) = ((N - K : ℕ) : ℝ) / N := by
            rw [Nat.cast_sub hKN, hx]; field_simp
          rw [he, div_pow, mul_div_assoc', div_le_one (by positivity)] at hd
          exact_mod_cast hd
        -- counting
        set A : Finset (Fin T → Finset E) :=
          Fintype.piFinset (fun _ => Finset.powersetCard m (Finset.univ : Finset E)) with hA
        set B : Finset (Fin T → Finset E) :=
          Fintype.piFinset (fun _ => (Finset.powersetCard m (Finset.univ : Finset E)).filter
            (fun s => ¬ s ⊆ Xstar)) with hB
        have h1 : {samples : Fin T → Finset E | ∀ j, (samples j).card = m} = (A : Set _) := by
          ext s; simp [hA, Finset.mem_powersetCard]
        have h2 : {samples : Fin T → Finset E |
                (∀ j, (samples j).card = m) ∧ ∃ j, samples j ⊆ Xstar} = ((A \ B : Finset _) : Set _) := by
          ext s; simp [hA, hB, Finset.mem_powersetCard]
          intro hall; constructor
          · rintro ⟨j, hj⟩; exact ⟨j, fun _ => hj⟩
          · rintro ⟨j, hj⟩; exact ⟨j, hj (hall j)⟩
        have hBA : B ⊆ A := by
          intro s hs
          simp only [hA, hB, Fintype.mem_piFinset, Finset.mem_filter] at hs ⊢
          exact fun j => (hs j).1
        have hcA : A.card = N ^ T := by
          rw [hA, Fintype.card_piFinset]; simp [Finset.card_powersetCard, hN]; rfl
        have hfilt : ((Finset.powersetCard m (Finset.univ : Finset E)).filter
            (fun s => s ⊆ Xstar)) = Finset.powersetCard m Xstar := by
          ext s; simp [Finset.mem_powersetCard]; tauto
        have hcB : B.card = (N - K) ^ T := by
          rw [hB, Fintype.card_piFinset]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          have := Finset.card_filter_add_card_filter_not
            (s := Finset.powersetCard m (Finset.univ : Finset E)) (fun s => s ⊆ Xstar)
          rw [hfilt, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ] at this
          change K + _ = N at this
          omega
        rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hBA, hcA, hcB]
        have : (N - K) ^ T ≤ N ^ T := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        omega

end XOSMax.Supplement

theorem solution : type_of% @XOSMax.Supplement.claim_7_p2o_stage3 := @XOSMax.Supplement.claim_7_p2o_stage3
