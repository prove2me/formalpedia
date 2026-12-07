-- Prove2me | solution 1 for SecSampling.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:03:53.322014+00:00
-- url     : https://prove2.me/submissions/afbd8130-b45b-4b5f-a82d-08caff4a271f

import Definitions.hex_a4.hex_8f.Def_SecSampling_Supplement_ROSp

open Set

open SecSampling
open SecSampling.Supplement

/-- **Lemma 4** (Correa et al., arXiv:2011.07869v1, p.12, PDF p.13; proof p.29,
PDF p.30). There is a unique sequence `t*` whose coordinates in `(0,1)` solve Eq. (2). It is
admissible and, simultaneously for every `p ∈ [0,1)`, maximizes Eq. (1).

**Formalization Note.** Coordinate `i` is the paper's `i+1`. Following the proof, maximality is
stated over every `[0,1]`-valued sequence, not merely over monotone admissible sequences: the
paper first relaxes monotonicity, solves the separable problem, and then proves that `t*` is
increasing. Since `t*` is quantified before `p`, its independence of `p` is literal. -/
theorem solution :
    ∃! tstar : ℕ → ℝ,
      IsAdmissible tstar ∧
      (∀ i : ℕ, tstar i ∈ Ioo (0 : ℝ) 1 ∧ thresholdEquation i (tstar i)) ∧
      ∀ (p : ℝ), p ∈ Ico (0 : ℝ) 1 →
        ∀ t : ℕ → ℝ, (∀ i, t i ∈ Icc (0 : ℝ) 1) → eqOne p t ≤ eqOne p tstar := by
          obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ → ℝ, ∀ i x, E i x = Real.log (x⁻¹) +
              ∑ j ∈ Finset.range i, ((x⁻¹) ^ (j + 1) - 1) / (j + 1 : ℝ) := ⟨_, fun _ _ => rfl⟩
          have hTE : ∀ i x, thresholdEquation i x ↔ E i x = 1 := by
            intro i x; simp only [thresholdEquation, hE, one_div]
          have hEderiv : ∀ i (x : ℝ), 0 < x →
              HasDerivAt (E i) (-∑ j ∈ Finset.range (i + 1), (x⁻¹) ^ (j + 1)) x := by
            intro i x hx
            induction i with
            | zero =>
              have h0 : E 0 = fun y => Real.log (y⁻¹) := by
                funext y; rw [hE]; simp
              rw [h0]
              have := ((hasDerivAt_inv hx.ne').log (inv_ne_zero hx.ne'))
              convert this using 1
              rw [Finset.sum_range_one, zero_add, pow_one]
              field_simp
            | succ n ih =>
              have h2 : HasDerivAt (fun y : ℝ => ((y⁻¹) ^ (n + 1) - 1) / (n + 1 : ℝ))
                  (-(x⁻¹) ^ (n + 2)) x := by
                refine ((((hasDerivAt_inv hx.ne').fun_pow (n+1)).sub_const 1).div_const
                  ((n:ℝ) + 1)).congr_deriv ?_
                rw [Nat.add_sub_cancel]
                push_cast
                have hn : (n:ℝ) + 1 ≠ 0 := by positivity
                rw [mul_assoc, mul_div_cancel_left₀ _ hn, ← inv_pow]
                ring
              have h3 : E (n+1) = fun y => E n y + ((y⁻¹) ^ (n + 1) - 1) / (n + 1 : ℝ) := by
                funext y; rw [hE, hE, Finset.sum_range_succ]; push_cast; ring
              rw [h3]
              refine (ih.add h2).congr_deriv ?_
              rw [Finset.sum_range_succ _ (n+1)]; ring
          have hEanti : ∀ i (x y : ℝ), 0 < x → x < y → E i y < E i x := by
            intro i x y hx hxy
            rw [hE, hE]
            have hy : 0 < y := hx.trans hxy
            have h1 : Real.log y⁻¹ < Real.log x⁻¹ :=
              Real.log_lt_log (inv_pos.mpr hy) ((inv_lt_inv₀ hy hx).mpr hxy)
            have h2 : ∑ j ∈ Finset.range i, ((y⁻¹) ^ (j + 1) - 1) / (j + 1 : ℝ) ≤
                ∑ j ∈ Finset.range i, ((x⁻¹) ^ (j + 1) - 1) / (j + 1 : ℝ) := by
              apply Finset.sum_le_sum
              intro j _
              have : y⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hy hx).mpr hxy.le
              have := pow_le_pow_left₀ (inv_pos.mpr hy).le this (j+1)
              gcongr
            linarith
          have hE1 : ∀ i, E i 1 = 0 := by intro i; rw [hE]; simp
          have hEnonneg : ∀ i (x : ℝ), 0 < x → x ≤ 1 → 0 ≤ E i x := by
            intro i x hx hx1
            rcases eq_or_lt_of_le hx1 with h | h
            · rw [h, hE1]
            · have := hEanti i x 1 hx h; rw [hE1] at this; linarith
          have hEcont : ∀ i, ContinuousOn (E i) (Ioi 0) :=
            fun i x hx => (hEderiv i x hx).continuousAt.continuousWithinAt
          have hint : ∀ i (u v : ℝ), 0 < u → 0 < v →
              IntervalIntegrable (fun s => 1 - E i s) MeasureTheory.volume u v := by
            intro i u v hu hv
            apply ContinuousOn.intervalIntegrable
            apply (continuousOn_const.sub (hEcont i)).mono
            intro x hx
            exact lt_of_lt_of_le (lt_min hu hv) hx.1
          have hex : ∀ i, ∃ x, x ∈ Ioo (0:ℝ) 1 ∧ E i x = 1 := by
            intro i
            have he1 : Real.exp (-1) < 1 := by
              rw [Real.exp_lt_one_iff]; norm_num
            have he0 : 0 < Real.exp (-1) := Real.exp_pos _
            have hEe : 1 ≤ E i (Real.exp (-1)) := by
              rw [hE]
              have : Real.log (Real.exp (-1))⁻¹ = 1 := by
                rw [← Real.exp_neg, neg_neg, Real.log_exp]
              rw [this]
              have : 0 ≤ ∑ j ∈ Finset.range i, (((Real.exp (-1))⁻¹) ^ (j + 1) - 1) / (j + 1 : ℝ) := by
                apply Finset.sum_nonneg; intro j _
                apply div_nonneg _ (by positivity)
                have : 1 ≤ (Real.exp (-1))⁻¹ := (one_le_inv₀ he0).mpr he1.le
                have := one_le_pow₀ this (n := j+1)
                linarith
              linarith
            have hcont : ContinuousOn (E i) (Icc (Real.exp (-1)) 1) :=
              (hEcont i).mono (fun x hx => lt_of_lt_of_le he0 hx.1)
            obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc' he1.le hcont
              (show (1:ℝ) ∈ Icc (E i 1) (E i (Real.exp (-1))) from ⟨by rw [hE1]; norm_num, hEe⟩)
            refine ⟨x, ⟨he0.trans_le hx.1, lt_of_le_of_ne hx.2 ?_⟩, hx1⟩
            rintro rfl; rw [hE1] at hx1; norm_num at hx1
          choose tstar htstar using hex
          have hmono : StrictMono tstar := by
            apply strictMono_nat_of_lt_succ
            intro i
            obtain ⟨⟨h0, h1⟩, hE_i⟩ := htstar i
            obtain ⟨⟨h0', h1'⟩, hE_i'⟩ := htstar (i+1)
            by_contra hcon
            push Not at hcon
            have hgt : E i (tstar i) < E (i+1) (tstar i) := by
              rw [hE, hE, Finset.sum_range_succ]
              have : 0 < (((tstar i)⁻¹) ^ (i + 1) - 1) / (i + 1 : ℝ) := by
                apply div_pos _ (by positivity)
                have : 1 < (tstar i)⁻¹ := (one_lt_inv₀ h0).mpr h1
                have := one_lt_pow₀ this (n := i+1) (by omega)
                linarith
              push_cast
              linarith
            have hle : E (i+1) (tstar i) ≤ E (i+1) (tstar (i+1)) := by
              rcases hcon.lt_or_eq with h | h
              · exact (hEanti _ _ _ h0' h).le
              · rw [h]
            linarith
          obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ → ℝ, ∀ i a, f i a = 1 - a - ∫ x in a..1,
              ∑ j ∈ Finset.range (i + 1), (x - a) / x ^ (j + 1) := ⟨_, fun _ _ => rfl⟩
          have heq : ∀ p t, eqOne p t = ∑' i, p ^ i * f i (max p (t i)) := by
            intro p t; simp only [eqOne, hf]
          have hK : ∀ i a, 0 < a → a ≤ 1 → f i a = ∫ s in a..1, (1 - E i s) := by
            intro i a ha0 ha1
            have hEint : IntervalIntegrable (E i) MeasureTheory.volume a 1 := by
              apply ContinuousOn.intervalIntegrable
              apply (hEcont i).mono
              intro x hx; rw [uIcc_of_le ha1] at hx; exact lt_of_lt_of_le ha0 hx.1
            have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := 1)
              (u := fun x => x - a) (u' := fun _ => 1) (v := E i)
              (v' := fun x => -∑ j ∈ Finset.range (i + 1), (x⁻¹) ^ (j + 1)) ?_ ?_ ?_ ?_
            · rw [hf, intervalIntegral.integral_sub intervalIntegrable_const hEint,
                intervalIntegral.integral_const]
              have h1 : ∫ x in a..1, ∑ j ∈ Finset.range (i + 1), (x - a) / x ^ (j + 1) =
                  - ∫ x in a..1, (x - a) * -∑ j ∈ Finset.range (i + 1), (x⁻¹) ^ (j + 1) := by
                rw [← intervalIntegral.integral_neg]
                congr 1; funext x
                rw [mul_neg, neg_neg, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                rw [inv_pow, div_eq_mul_inv]
              rw [h1, hibp]
              simp only [hE1, sub_self, zero_mul, mul_zero, one_mul, smul_eq_mul, mul_one]
              ring
            · intro x _; exact (hasDerivAt_id' x).sub_const a
            · intro x hx; rw [uIcc_of_le ha1] at hx; exact hEderiv i x (lt_of_lt_of_le ha0 hx.1)
            · exact intervalIntegrable_const
            · apply ContinuousOn.intervalIntegrable
              apply ContinuousOn.neg
              apply continuousOn_finsetSum
              intro j _
              apply ContinuousOn.pow
              apply ContinuousOn.inv₀ continuousOn_id
              intro x hx; rw [uIcc_of_le ha1] at hx; exact (lt_of_lt_of_le ha0 hx.1).ne'
          have hcmp : ∀ p, p ∈ Ico (0:ℝ) 1 → ∀ i a, 0 < a → p ≤ a → a ≤ 1 →
              f i a ≤ f i (max p (tstar i)) := by
            intro p hp i a ha0 hpa ha1
            obtain ⟨⟨c0, c1⟩, hc⟩ := htstar i
            have hb0 : 0 < max p (tstar i) := lt_of_lt_of_le c0 (le_max_right _ _)
            have hb1 : max p (tstar i) ≤ 1 := max_le hp.2.le c1.le
            rw [hK i a ha0 ha1, hK i _ hb0 hb1, ← intervalIntegral.integral_add_adjacent_intervals
              (hint i a _ ha0 hb0) (hint i _ 1 hb0 one_pos)]
            suffices ∫ s in a..(max p (tstar i)), (1 - E i s) ≤ 0 by linarith
            rcases le_or_gt a (max p (tstar i)) with hab | hab
            · rcases eq_or_lt_of_le hab with h | h
              · rw [h, intervalIntegral.integral_same]
              · have hbc : max p (tstar i) = tstar i := by
                  rcases le_total p (tstar i) with h' | h'
                  · exact max_eq_right h'
                  · exfalso; have := max_eq_left h'; linarith
                have : ∫ s in a..(max p (tstar i)), (1 - E i s) ≤
                    ∫ s in a..(max p (tstar i)), (0:ℝ) := by
                  apply intervalIntegral.integral_mono_on hab (hint i a _ ha0 hb0)
                    intervalIntegrable_const
                  intro s hs
                  have : 1 ≤ E i s := by
                    rw [hbc] at hs
                    rcases eq_or_lt_of_le hs.2 with h2 | h2
                    · rw [h2, hc]
                    · have := hEanti i s _ (lt_of_lt_of_le ha0 hs.1) h2; linarith
                  linarith
                simpa using this
            · rw [intervalIntegral.integral_symm]
              have : 0 ≤ ∫ s in (max p (tstar i))..a, (1 - E i s) := by
                apply intervalIntegral.integral_nonneg hab.le
                intro s hs
                have : E i s ≤ 1 := by
                  rcases eq_or_lt_of_le (le_trans (le_max_right p (tstar i)) hs.1) with h2 | h2
                  · rw [← h2, hc]
                  · have := hEanti i _ s c0 h2; linarith
                linarith
              linarith
          have hbnd : ∀ p, p ∈ Ico (0:ℝ) 1 → ∀ i,
              0 ≤ f i (max p (tstar i)) ∧ f i (max p (tstar i)) ≤ 1 := by
            intro p hp i
            obtain ⟨⟨c0, c1⟩, hc⟩ := htstar i
            have hb0 : 0 < max p (tstar i) := lt_of_lt_of_le c0 (le_max_right _ _)
            have hb1 : max p (tstar i) ≤ 1 := max_le hp.2.le c1.le
            rw [hK i _ hb0 hb1]
            constructor
            · apply intervalIntegral.integral_nonneg hb1
              intro s hs
              have : E i s ≤ 1 := by
                rcases eq_or_lt_of_le (le_trans (le_max_right p (tstar i)) hs.1) with h2 | h2
                · rw [← h2, hc]
                · have := hEanti i _ s c0 h2; linarith
              linarith
            · calc ∫ s in (max p (tstar i))..1, (1 - E i s) ≤ ∫ s in (max p (tstar i))..1, (1:ℝ) := by
                    apply intervalIntegral.integral_mono_on hb1 (hint i _ 1 hb0 one_pos)
                      intervalIntegrable_const
                    intro s hs
                    have := hEnonneg i s (lt_of_lt_of_le hb0 hs.1) hs.2
                    linarith
                _ = 1 - max p (tstar i) := by simp
                _ ≤ 1 := by linarith
          have hf00 : f 0 0 = 0 := by
            rw [hf]
            have : ∫ x in (0:ℝ)..1, ∑ j ∈ Finset.range (0 + 1), (x - 0) / x ^ (j + 1) =
                ∫ x in (0:ℝ)..1, (1:ℝ) := by
              apply intervalIntegral.integral_congr_ae
              refine Filter.Eventually.of_forall (fun x hx => ?_)
              rw [uIoc_of_le zero_le_one] at hx
              simp only [zero_add, Finset.sum_range_one, pow_one, sub_zero]
              exact div_self hx.1.ne'
            rw [this]; simp
          refine ⟨tstar, ⟨⟨hmono, fun i => ⟨(htstar i).1.1.le, (htstar i).1.2⟩⟩,
            fun i => ⟨(htstar i).1, (hTE i _).mpr (htstar i).2⟩, ?_⟩, ?_⟩
          · intro p hp t ht
            rw [heq, heq]
            have hsum : Summable (fun i => p ^ i * f i (max p (tstar i))) := by
              apply Summable.of_nonneg_of_le
                (fun i => mul_nonneg (pow_nonneg hp.1 i) (hbnd p hp i).1) (fun i => ?_)
                (summable_geometric_of_lt_one hp.1 hp.2)
              calc p ^ i * f i _ ≤ p ^ i * 1 :=
                    mul_le_mul_of_nonneg_left (hbnd p hp i).2 (pow_nonneg hp.1 i)
                _ = p ^ i := mul_one _
            have hterm : ∀ i, p ^ i * f i (max p (t i)) ≤ p ^ i * f i (max p (tstar i)) := by
              intro i
              rcases eq_or_lt_of_le hp.1 with hp0 | hp0
              · subst hp0
                rcases Nat.eq_zero_or_pos i with hi | hi
                · subst hi
                  simp only [pow_zero, one_mul]
                  rcases eq_or_lt_of_le (le_max_left (0:ℝ) (t 0)) with h | h
                  · rw [← h, hf00]; exact (hbnd 0 hp 0).1
                  · exact hcmp 0 hp 0 _ h (le_max_left _ _) (max_le zero_le_one (ht 0).2)
                · simp [zero_pow hi.ne']
              · apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.1 i)
                exact hcmp p hp i _ (lt_of_lt_of_le hp0 (le_max_left _ _)) (le_max_left _ _)
                  (max_le hp.2.le (ht i).2)
            by_cases hs : Summable (fun i => p ^ i * f i (max p (t i)))
            · exact hs.tsum_le_tsum hterm hsum
            · rw [tsum_eq_zero_of_not_summable hs]
              exact tsum_nonneg (fun i => mul_nonneg (pow_nonneg hp.1 i) (hbnd p hp i).1)
          · rintro y ⟨_, hy, _⟩
            funext i
            obtain ⟨⟨a0, a1⟩, ha⟩ := hy i
            rw [hTE] at ha
            obtain ⟨⟨b0, b1⟩, hb⟩ := htstar i
            rcases lt_trichotomy (y i) (tstar i) with h | h | h
            · have := hEanti i _ _ a0 h; linarith
            · exact h
            · have := hEanti i _ _ b0 h; linarith
