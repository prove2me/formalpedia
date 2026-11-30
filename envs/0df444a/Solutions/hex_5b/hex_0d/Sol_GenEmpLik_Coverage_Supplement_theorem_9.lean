-- Prove2me | solution 1 for GenEmpLik.Coverage.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:08.488862+00:00
-- url     : https://prove2.me/submissions/7f0df487-8cbf-484f-8ebb-a71d95f3cc43

import Mathlib
import Definitions.hex_ac.hex_70.Def_GenEmpLik_Coverage_AssumptionA
import Definitions.hex_05.hex_d7.Def_GenEmpLik_Coverage_Supplement_DonskerClass
import Definitions.hex_86.hex_be.Def_GenEmpLik_Coverage_Supplement_uniformRemainder

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open GenEmpLik
open GenEmpLik.Coverage
open GenEmpLik.Coverage.Supplement

/-- Theorem 9, p. 22: uniform expansion for an arbitrary Donsker class with
an absolute L² envelope (the absolute value is explicit in Lemma 14, p. 35). -/
theorem solution
    {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → Ξ) (h : ι → Ξ → ℝ) (M : Ξ → ℝ)
    (f : ℝ → EReal) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hA : GenEmpLik.Coverage.AssumptionA f)
    (hξmeas : ∀ i, Measurable (ξ i))
    (hξindep : iIndepFun ξ μ)
    (hξident : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hM : Measurable M) (hMnonneg : ∀ z, 0 ≤ M z)
    (henvelope : ∀ i z, |h i z| ≤ M z)
    (hM2 : Integrable (fun z => M z ^ 2) (μ.map (ξ 0)))
    (hDonsker : IsDonsker μ (μ.map (ξ 0)) ξ h) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => μ {ω | ∃ j : ι,
      δ < Real.sqrt (n : ℝ) *
        |uniformRemainder f ρ (fun i : Fin n => h j (ξ i ω))|}) atTop (𝓝 0) := by
          have hf1 : f 1 = 0 := hA.1.map_one
          have L1 :
            ∀ κ : ℝ, 0 < κ → κ < 1 → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
              (∀ t : ℝ, |t| ≤ ε → (((1 - κ) * t ^ 2 : ℝ) : EReal) ≤ f (1 + t) ∧
                f (1 + t) ≤ (((1 + κ) * t ^ 2 : ℝ) : EReal)) ∧
              ∀ t : ℝ, -1 ≤ t → ε < |t| → (((1 - κ) * ε * |t| : ℝ) : EReal) ≤ f (1 + t) := by
            clear hDonsker hM2 henvelope hMnonneg hM hξident hξindep hξmeas hρ
            intro κ hκ hκ1
            obtain ⟨hphi, -, a, b, ha0, ha1, hb1, hC, hd1, hd2⟩ := hA
            set g : ℝ → ℝ := fun t : ℝ => (f t).toReal with hg
            have hgf : ∀ t : ℝ, 0 < t → f t = ((g t : ℝ) : EReal) := by
              intro t ht
              exact (EReal.coe_toReal (hphi.ne_top_of_pos t ht) (hphi.ne_bot t)).symm
            have hg1 : g 1 = 0 := by simp [hg, hphi.map_one]
            have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
            have hC2 : ContDiffOn ℝ 2 g (Set.Ioo a b) := hC.of_le (by norm_num)
            have hdiff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ g t := fun t ht =>
              (hC2.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds ht)
            have hdd : ContDiffOn ℝ 1 (deriv g) (Set.Ioo a b) :=
              ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hopen).1 (by simpa [one_add_one_eq_two] using hC2)).2.2
            have h1mem : (1:ℝ) ∈ Set.Ioo a b := ⟨ha1, hb1⟩
            have hd1diff : DifferentiableAt ℝ (deriv g) 1 :=
              (hdd.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds h1mem)
            have hder : HasDerivAt (deriv g) 2 1 := by
              have := hd1diff.hasDerivAt
              rw [show deriv (deriv g) 1 = 2 by rw [← hd2, iteratedDeriv_succ, iteratedDeriv_one]] at this
              exact this
            have hlit := hder.isLittleO
            have hev : ∀ᶠ x in 𝓝 (1:ℝ), |deriv g x - 2 * (x - 1)| ≤ κ * |x - 1| := by
              have := (Asymptotics.isLittleO_iff.1 hlit) hκ
              filter_upwards [this] with x hx
              simp only [hd1, smul_eq_mul, Real.norm_eq_abs] at hx
              rwa [show deriv g x - 2 * (x - 1) = deriv g x - 0 - (x - 1) * 2 by ring]
            have hev2 := hev.and (hopen.mem_nhds h1mem)
            obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev2
            obtain ⟨ε, hε0, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < min r 1 := exists_between (lt_min hr one_pos)
            have hε1 : ε < 1 := hεr.trans_le (min_le_right _ _)
            have hεr' : ε < r := hεr.trans_le (min_le_left _ _)
            have hsmall : ∀ t : ℝ, |t| ≤ ε → |g (1 + t) - t ^ 2| ≤ κ * t ^ 2 := by
              intro t ht
              have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
                (f := fun x => g x - (x - 1) ^ 2) (f' := fun x => deriv g x - 2 * (x - 1))
                (s := Set.Icc (1 - |t|) (1 + |t|)) (C := κ * |t|) (x := 1) (y := 1 + t) ?_ ?_ (convex_Icc _ _) ?_ ?_
              · simp only [hg1, Real.norm_eq_abs] at key
                have e1 : g (1 + t) - (1 + t - 1) ^ 2 - (0 - (1 - 1) ^ 2) = g (1 + t) - t ^ 2 := by ring
                rw [e1] at key
                calc _ ≤ _ := key
                  _ = κ * t ^ 2 := by
                    rw [show 1 + t - 1 = t by ring, mul_assoc, ← pow_two, sq_abs]
              · intro x hx
                have hx' : |x - 1| ≤ |t| := by
                  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
                have hxm := (hball (y := x) (by rw [Real.dist_eq]; linarith)).2
                have h1 := (hdiff x hxm).hasDerivAt
                have h2 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (x - 1)) x := by
                  have := ((hasDerivAt_id x).sub_const 1).pow 2
                  simpa [Pi.pow_def] using this
                exact (h1.sub h2).hasDerivWithinAt
              · intro x hx
                have hx' : |x - 1| ≤ |t| := by
                  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
                have hxm := (hball (y := x) (by rw [Real.dist_eq]; linarith)).1
                rw [Real.norm_eq_abs]
                exact hxm.trans (mul_le_mul_of_nonneg_left hx' hκ.le)
              · constructor <;> linarith [abs_nonneg t]
              · constructor <;> linarith [neg_abs_le t, le_abs_self t]
            have hpos : ∀ t : ℝ, |t| ≤ ε → 0 < 1 + t := by
              intro t ht; linarith [neg_abs_le t]
            refine ⟨ε, hε0, hε1, ?_, ?_⟩
            · intro t ht
              have := abs_le.1 (hsmall t ht)
              rw [hgf _ (hpos t ht)]
              constructor
              · exact EReal.coe_le_coe_iff.2 (by linarith [this.1])
              · exact EReal.coe_le_coe_iff.2 (by linarith [this.2])
            · intro t ht1 ht
              have htp : 0 < |t| := hε0.trans ht
              set θ := ε / |t| with hθ
              have hθ0 : 0 < θ := div_pos hε0 htp
              have hθ1 : θ < 1 := (div_lt_one htp).2 ht
              have hconv := hphi.convex (1 + t) 1 θ (by linarith) (by norm_num) hθ0.le hθ1.le
              rw [hphi.map_one, mul_zero, add_zero] at hconv
              have e1 : θ * (1 + t) + (1 - θ) * 1 = 1 + θ * t := by ring
              rw [e1] at hconv
              have hθt : |θ * t| = ε := by
                rw [abs_mul, abs_of_pos hθ0, hθ, div_mul_cancel₀ _ htp.ne']
              have hlow : (((1 - κ) * ε ^ 2 : ℝ) : EReal) ≤ f (1 + θ * t) := by
                have h3 := abs_le.1 (hsmall (θ * t) hθt.le)
                have h4 : (θ * t) ^ 2 = ε ^ 2 := by rw [← sq_abs, hθt]
                rw [hgf _ (hpos _ hθt.le)]
                refine EReal.coe_le_coe_iff.2 ?_
                rw [h4] at h3
                linarith [h3.1]
              have hc := hlow.trans hconv
              rcases eq_or_ne (f (1 + t)) ⊤ with htop | htop
              · rw [htop]; exact le_top
              · have hco := (EReal.coe_toReal htop (hphi.ne_bot _))
                rw [← hco] at hc ⊢
                rw [← EReal.coe_mul] at hc
                have hc' := EReal.coe_le_coe_iff.1 hc
                refine EReal.coe_le_coe_iff.2 ?_
                have : (1 - κ) * ε * |t| * θ ≤ (f (1 + t)).toReal * θ := by
                  calc (1 - κ) * ε * |t| * θ = (1 - κ) * ε ^ 2 := by rw [hθ]; field_simp
                    _ ≤ _ := by linarith
                exact le_of_mul_le_mul_right this hθ0
          have L2 :
            ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 2 → ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < n → ∀ (z : Fin n → ℝ) (D : ℝ),
              0 ≤ D → (∀ i, |z i - VarianceRegularization.Expansion.empMean z| ≤ D) →
              Real.sqrt n * |uniformRemainder f ρ z| ≤
                κ * (Real.sqrt ρ * Real.sqrt (VarianceRegularization.Expansion.empVar z)) + K * D / Real.sqrt n := by
            clear hDonsker hM2 henvelope hMnonneg hM hξident hξindep hξmeas hA
            intro κ hκ0 hκ1
            obtain ⟨ε, hε0, hε1, hsm, hlg⟩ := L1 κ hκ0 (by linarith)
            refine ⟨2 * ρ / ε, by positivity, ?_⟩
            intro n hn z D hD hDz
            have hnR : (0:ℝ) < n := Nat.cast_pos.2 hn
            set r := Real.sqrt n with hr
            have hr0 : 0 < r := Real.sqrt_pos.2 hnR
            have hrr : r ^ 2 = n := Real.sq_sqrt hnR.le
            set m := VarianceRegularization.Expansion.empMean z with hm
            set V := VarianceRegularization.Expansion.empVar z with hV
            set w : Fin n → ℝ := fun i => z i - m with hw
            have hmn : ∑ i, z i = n * m := by
              rw [hm]; unfold VarianceRegularization.Expansion.empMean; field_simp
            have hw0 : ∑ i, w i = 0 := by
              simp only [hw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, hmn, sub_self]
            have hw2 : ∑ i, w i ^ 2 = n * V := by
              have e : ∀ i, w i ^ 2 = z i ^ 2 - 2 * m * z i + m ^ 2 := fun i => by simp only [hw]; ring
              simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmn,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [hV]; unfold VarianceRegularization.Expansion.empVar
              rw [← hm]; field_simp; ring
            have hV0 : 0 ≤ V := by
              have : 0 ≤ n * V := hw2 ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
              exact nonneg_of_mul_nonneg_right this hnR
            set s := Real.sqrt V with hs
            have hs0 : 0 ≤ s := Real.sqrt_nonneg _
            have hss : s ^ 2 = V := Real.sq_sqrt hV0
            set a := Real.sqrt ρ with ha
            have ha0 : 0 ≤ a := Real.sqrt_nonneg _
            have haa : a ^ 2 = ρ := Real.sq_sqrt hρ
            have hsq : Real.sqrt (ρ / n * V) = a * s / r := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_div hρ]; ring
            clear_value s a r V
            have hcoe : ∀ g : Fin n → ℝ, ((∑ i, g i : ℝ) : EReal) = ∑ i, (g i : EReal) := by
              intro g
              exact map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) g Finset.univ
            set U := PhiDivRobust.Counterpart.probUncertaintySet f (fun _ : Fin n => (1 : ℝ) / n) (ρ / n) with hU
            -- membership
            have hmemU : ∀ t : Fin n → ℝ, ∑ i, t i = 0 → (∀ i, |t i| ≤ ε) → ∑ i, (1 + κ) * t i ^ 2 ≤ ρ →
                (fun i => (1 + t i) / n) ∈ U := by
              intro t ht0 hte ht2
              refine ⟨?_, ?_, ?_⟩
              · intro i
                have := (abs_le.1 (hte i)).1
                exact div_nonneg (by linarith) hnR.le
              · rw [← Finset.sum_div, Finset.sum_add_distrib, ht0]
                simp [hnR.ne']
              · unfold PhiDivRobust.Counterpart.phiDiv
                have hb : ∀ i ∈ (Finset.univ : Finset (Fin n)), (((1:ℝ) / n : ℝ) : EReal) * f ((1 + t i) / n / (1 / n)) ≤
                    (((1 / n) * ((1 + κ) * t i ^ 2) : ℝ) : EReal) := by
                  intro i _
                  rw [show (1 + t i) / n / (1 / n) = 1 + t i by field_simp, EReal.coe_mul]
                  exact mul_le_mul_of_nonneg_left (hsm _ (hte i)).2 (EReal.coe_nonneg.2 (by positivity))
                refine (Finset.sum_le_sum hb).trans ?_
                rw [← hcoe]
                refine EReal.coe_le_coe_iff.2 ?_
                rw [← Finset.mul_sum]
                calc _ ≤ 1 / (n:ℝ) * ρ := by gcongr
                  _ = _ := by ring
            -- value in terms of t
            have hval : ∀ t : Fin n → ℝ, ∑ i, t i = 0 →
                ∑ i, (1 + t i) / n * z i = m + (∑ i, t i * w i) / n := by
              intro t ht0
              have e : ∀ i, (1 + t i) / n * z i = (z i + t i * w i + t i * m) / n := fun i => by
                simp only [hw]; ring
              simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ht0, hmn]
              field_simp; ring
            -- upper bound
            have hup : ∀ p ∈ U, ∑ i, p i * z i ≤ m + ((1 + κ) * (a * s) + 2 * ρ / ε * D / r) / r := by
              intro p hp
              obtain ⟨hp0, hp1, hpd⟩ := hp
              set t : Fin n → ℝ := fun i => n * p i - 1 with ht
              have hpt : ∀ i, p i = (1 + t i) / n := fun i => by simp only [ht]; field_simp; ring
              have ht1 : ∀ i, -1 ≤ t i := fun i => by
                have : 0 ≤ n * p i := mul_nonneg hnR.le (hp0 i)
                simp only [ht]; linarith
              have ht0 : ∑ i, t i = 0 := by
                simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
                simp
              set q : ℝ → ℝ := fun x => if |x| ≤ ε then (1 - κ) * x ^ 2 else (1 - κ) * ε * |x| with hq
              have hqf : ∀ x, -1 ≤ x → ((q x : ℝ) : EReal) ≤ f (1 + x) := by
                intro x hx
                simp only [hq]
                split_ifs with hx2
                · exact (hsm x hx2).1
                · exact hlg x hx (not_le.1 hx2)
              have hqs : ∑ i, q (t i) ≤ ρ := by
                unfold PhiDivRobust.Counterpart.phiDiv at hpd
                have hb : ∀ i ∈ (Finset.univ : Finset (Fin n)), (((1 / n) * q (t i) : ℝ) : EReal) ≤
                    (((1:ℝ) / n : ℝ) : EReal) * f (p i / (1 / n)) := by
                  intro i _
                  rw [hpt i, show (1 + t i) / n / (1 / n) = 1 + t i by field_simp, EReal.coe_mul]
                  exact mul_le_mul_of_nonneg_left (hqf _ (ht1 i)) (EReal.coe_nonneg.2 (by positivity))
                have h1 := (Finset.sum_le_sum hb).trans hpd
                rw [← hcoe] at h1
                have h2 := EReal.coe_le_coe_iff.1 h1
                rw [← Finset.mul_sum, one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hnR] at h2
                exact h2
              -- split
              set A : Fin n → ℝ := fun i => if |t i| ≤ ε then t i else 0 with hAd
              set B : Fin n → ℝ := fun i => if |t i| ≤ ε then 0 else |t i| with hBd
              have hAB : ∀ i, (1 - κ) * A i ^ 2 + (1 - κ) * ε * B i = q (t i) := by
                intro i; simp only [hAd, hBd, hq]; split_ifs <;> ring
              have hA0 : 0 ≤ ∑ i, A i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
              have hB0i : ∀ i, 0 ≤ B i := fun i => by
                simp only [hBd]; split_ifs
                · exact le_rfl
                · exact abs_nonneg _
              have hB0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB0i i
              have hABs : (1 - κ) * ∑ i, A i ^ 2 + (1 - κ) * ε * ∑ i, B i ≤ ρ := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                simpa only [hAB] using hqs
              have hAs : ∑ i, A i ^ 2 ≤ (1 + κ) ^ 2 * ρ := by
                have h1 : (1 - κ) * ∑ i, A i ^ 2 ≤ ρ := by
                  have : 0 ≤ (1 - κ) * ε * ∑ i, B i := mul_nonneg (mul_nonneg (by linarith) hε0.le) hB0
                  linarith
                have h2 : 1 ≤ (1 - κ) * (1 + κ) ^ 2 := by
                  have hk2 : κ ^ 2 ≤ 1 / 4 := by
                    calc κ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hκ0.le hκ1 2
                      _ = 1 / 4 := by norm_num
                  have h0 : 0 ≤ κ * (1 - κ - κ ^ 2) := mul_nonneg hκ0.le (by linarith)
                  linarith only [h0, show (1 - κ) * (1 + κ) ^ 2 = 1 + κ * (1 - κ - κ ^ 2) by ring]
                have h3 : (1 - κ) * ∑ i, A i ^ 2 ≤ (1 - κ) * ((1 + κ) ^ 2 * ρ) := by
                  have h4 := mul_le_mul_of_nonneg_right h2 hρ
                  linarith only [h4, h1, show (1 - κ) * ((1 + κ) ^ 2 * ρ) = (1 - κ) * (1 + κ) ^ 2 * ρ by ring]
                exact le_of_mul_le_mul_left h3 (by linarith)
              have hBs : ∑ i, B i ≤ 2 * ρ / ε := by
                have h1 : (1 - κ) * ε * ∑ i, B i ≤ ρ := by
                  have : 0 ≤ (1 - κ) * ∑ i, A i ^ 2 := mul_nonneg (by linarith) hA0
                  linarith
                rw [le_div_iff₀ hε0]
                have : 1 / 2 * (ε * ∑ i, B i) ≤ (1 - κ) * (ε * ∑ i, B i) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hκ1]) (mul_nonneg hε0.le hB0)
                linarith only [this, h1, show (1 - κ) * (ε * ∑ i, B i) = (1 - κ) * ε * ∑ i, B i by ring, mul_comm ε (∑ i, B i)]
              have hterm : ∀ i, t i * w i ≤ A i * w i + B i * D := by
                intro i
                simp only [hAd, hBd]
                split_ifs
                · linarith
                · calc t i * w i ≤ |t i * w i| := le_abs_self _
                    _ = |t i| * |w i| := abs_mul _ _
                    _ ≤ |t i| * D := by gcongr; exact hDz i
                    _ = _ := by ring
              have hCS : ∑ i, A i * w i ≤ (1 + κ) * a * (r * s) := by
                refine le_of_sq_le_sq ?_ (by positivity) 
                calc (∑ i, A i * w i) ^ 2 ≤ (∑ i, A i ^ 2) * ∑ i, w i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
                  _ ≤ ((1 + κ) ^ 2 * ρ) * (n * V) := by rw [hw2]; gcongr
                  _ = _ := by rw [← haa, ← hrr, ← hss]; ring
              have hsumt : ∑ i, t i * w i ≤ (1 + κ) * a * (r * s) + 2 * ρ / ε * D := by
                calc _ ≤ ∑ i, (A i * w i + B i * D) := Finset.sum_le_sum fun i _ => hterm i
                  _ = ∑ i, A i * w i + (∑ i, B i) * D := by rw [Finset.sum_add_distrib, Finset.sum_mul]
                  _ ≤ _ := by gcongr
              have hv : ∑ i, p i * z i = m + (∑ i, t i * w i) / n := by
                rw [← hval t ht0]; simp only [hpt]
              rw [hv]
              have e : ((1 + κ) * (a * s) + 2 * ρ / ε * D / r) / r =
                  ((1 + κ) * a * (r * s) + 2 * ρ / ε * D) / n := by
                rw [← hrr]; field_simp
              rw [e]
              gcongr
            have hbdd : BddAbove ((fun p : Fin n → ℝ => ∑ i, p i * z i) '' U) := by
              refine ⟨m + ((1 + κ) * (a * s) + 2 * ρ / ε * D / r) / r, ?_⟩
              rintro _ ⟨p, hp, rfl⟩
              exact hup p hp
            have hle : ∀ t : Fin n → ℝ, ∑ i, t i = 0 → (∀ i, |t i| ≤ ε) → ∑ i, (1 + κ) * t i ^ 2 ≤ ρ →
                m + (∑ i, t i * w i) / n ≤ GenEmpLik.Expansion.robustMean f ρ z := by
              intro t h1 h2 h3
              rw [← hval t h1]
              exact le_csSup hbdd ⟨_, hmemU t h1 h2 h3, rfl⟩
            have hz1 : ∑ i : Fin n, (fun _ : Fin n => (0:ℝ)) i = 0 := Finset.sum_const_zero
            have hz2 : ∀ i : Fin n, |(fun _ : Fin n => (0:ℝ)) i| ≤ ε := fun i => by
              rw [abs_zero]; exact hε0.le
            have hz3 : ∑ i : Fin n, (1 + κ) * (fun _ : Fin n => (0:ℝ)) i ^ 2 ≤ ρ := by
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]
              exact hρ
            have hlow0 : m ≤ GenEmpLik.Expansion.robustMean f ρ z := by
              have h0 := hle (fun _ => 0) hz1 hz2 hz3
              simp only [zero_mul, Finset.sum_const_zero, zero_div, add_zero] at h0
              exact h0
            have hupR : GenEmpLik.Expansion.robustMean f ρ z ≤
                m + ((1 + κ) * (a * s) + 2 * ρ / ε * D / r) / r := by
              refine csSup_le ?_ ?_
              · exact ⟨_, ⟨_, hmemU (fun _ => 0) hz1 hz2 hz3, rfl⟩⟩
              · rintro _ ⟨p, hp, rfl⟩
                exact hup p hp
            have hKD : 0 ≤ 2 * ρ / ε * D / r := by positivity
            have hlow : (1 - κ) * (a * s) - 2 * ρ / ε * D / r ≤
                r * (GenEmpLik.Expansion.robustMean f ρ z - m) := by
              have hnn : 0 ≤ r * (GenEmpLik.Expansion.robustMean f ρ z - m) :=
                mul_nonneg hr0.le (by linarith)
              have has : (1 - κ) * (a * s) ≤ a * s := by
                have h0 : 0 ≤ κ * (a * s) := by positivity
                linarith only [h0, show (1 - κ) * (a * s) = a * s - κ * (a * s) by ring]
              by_cases hc : ε * r * s ≤ a * D
              · have : a * s ≤ 2 * ρ / ε * D / r := by
                  rw [le_div_iff₀ hr0, div_mul_eq_mul_div, le_div_iff₀ hε0]
                  have h1 : a * (ε * r * s) ≤ a * (a * D) := mul_le_mul_of_nonneg_left hc ha0
                  have h2 : 0 ≤ ρ * D := by positivity
                  have e1 : a * s * r * ε = a * (ε * r * s) := by ring
                  have e2 : a * (a * D) = ρ * D := by rw [← haa]; ring
                  rw [e1]
                  linarith only [h1, h2, e2]
                linarith
              · rw [not_le] at hc
                have hspos : 0 < s := by
                  rcases hs0.eq_or_lt with h | h
                  · rw [← h] at hc
                    have : 0 ≤ a * D := by positivity
                    simp at hc; linarith
                  · exact h
                set c := (1 - κ) * a / (r * s) with hcd
                have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (by linarith) ha0) (by positivity)
                have hcs : c * (r * s) = (1 - κ) * a := by rw [hcd]; field_simp
                have h := hle (fun i => c * w i) (by rw [← Finset.mul_sum, hw0, mul_zero]) ?_ ?_
                · have e : ∑ i, c * w i * w i = c * (r * s) * (r * s) := by
                    have : ∀ i, c * w i * w i = c * w i ^ 2 := fun i => by ring
                    simp only [this]
                    rw [← Finset.mul_sum, hw2, ← hrr, ← hss]; ring
                  rw [e, hcs] at h
                  have h4 : (1 - κ) * a * (r * s) / n ≤ GenEmpLik.Expansion.robustMean f ρ z - m := by linarith
                  have h5 := mul_le_mul_of_nonneg_left h4 hr0.le
                  have h6 : r * ((1 - κ) * a * (r * s) / n) = (1 - κ) * (a * s) := by
                    rw [← hrr]; field_simp
                  rw [h6] at h5
                  linarith
                · intro i
                  rw [abs_mul, abs_of_nonneg hc0]
                  have h1 : c * |w i| ≤ c * D := mul_le_mul_of_nonneg_left (hDz i) hc0
                  refine h1.trans ?_
                  rw [hcd, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                  have h0 : 0 ≤ κ * (a * D) := by positivity
                  linarith only [h0, hc, show (1 - κ) * a * D = a * D - κ * (a * D) by ring, show ε * (r * s) = ε * r * s by ring]
                · have e : ∑ i, (1 + κ) * (c * w i) ^ 2 = (1 + κ) * (c * (r * s)) ^ 2 := by
                    have : ∀ i, (1 + κ) * (c * w i) ^ 2 = (1 + κ) * c ^ 2 * w i ^ 2 := fun i => by ring
                    simp only [this]
                    rw [← Finset.mul_sum, hw2, ← hrr, ← hss]; ring
                  rw [e, hcs, mul_pow, haa]
                  have h2 : (1 + κ) * (1 - κ) ^ 2 ≤ 1 := by
                    have hk2 : κ ^ 2 ≤ 1 / 4 := by
                      calc κ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hκ0.le hκ1 2
                        _ = 1 / 4 := by norm_num
                    have h0 : 0 ≤ κ * (1 + κ - κ ^ 2) := mul_nonneg hκ0.le (by linarith)
                    linarith only [h0, show (1 + κ) * (1 - κ) ^ 2 = 1 - κ * (1 + κ - κ ^ 2) by ring]
                  have h3 := mul_le_mul_of_nonneg_right h2 hρ
                  linarith only [h3, show (1 + κ) * ((1 - κ) ^ 2 * ρ) = (1 + κ) * (1 - κ) ^ 2 * ρ by ring]
            have hupr : r * (GenEmpLik.Expansion.robustMean f ρ z - m) ≤
                (1 + κ) * (a * s) + 2 * ρ / ε * D / r := by
              have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hupR) hr0.le
              rwa [mul_div_cancel₀ _ hr0.ne'] at h1
            have hfin : r * |uniformRemainder f ρ z| = |r * (GenEmpLik.Expansion.robustMean f ρ z - m) - a * s| := by
              rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0]
              unfold uniformRemainder
              rw [← hm, ← hV, hsq]
              congr 1
              field_simp
            rw [hfin, abs_le]
            constructor
            · linarith only [hlow]
            · linarith only [hupr]
          clear hDonsker hξindep hA L1 hf1
          intro δ hδ
          set E : ENNReal := ∫⁻ ω, ENNReal.ofReal (M (ξ 0 ω) ^ 2) ∂μ with hE
          have hM2m : Measurable (fun z => M z ^ 2) := hM.pow_const 2
          have hE0 : E = ∫⁻ z, ENNReal.ofReal (M z ^ 2) ∂(μ.map (ξ 0)) := by
            rw [lintegral_map hM2m.ennreal_ofReal (hξmeas 0)]
          have hEfin : E ≠ ⊤ := by
            rw [hE0]
            exact hM2.lintegral_lt_top.ne
          have hEi : ∀ i, ∫⁻ ω, ENNReal.ofReal (M (ξ i ω) ^ 2) ∂μ = E := by
            intro i
            exact ((hξident i).comp hM2m.ennreal_ofReal).lintegral_eq
          -- tail part
          have htail : ∀ τ : ℝ, 0 < τ → Tendsto (fun n : ℕ =>
              (n : ENNReal) * μ {ω | τ * Real.sqrt n ≤ M (ξ 0 ω)}) atTop (𝓝 0) := by
            intro τ hτ
            set X : Ω → ENNReal := fun ω => ENNReal.ofReal (M (ξ 0 ω) ^ 2) with hX
            have hXm : Measurable X := (hM2m.comp (hξmeas 0)).ennreal_ofReal
            set S : ℕ → Set Ω := fun n => {ω | τ * Real.sqrt n ≤ M (ξ 0 ω)} with hS
            have hSm : ∀ n, MeasurableSet (S n) := fun n =>
              measurableSet_le measurable_const (hM.comp (hξmeas 0))
            have hSX : ∀ n : ℕ, ∀ ω ∈ S n, (n : ENNReal) * ENNReal.ofReal (τ ^ 2) ≤ X ω := by
              intro n ω hω
              have h1 : τ * Real.sqrt n ≤ M (ξ 0 ω) := hω
              have h2 : (n : ℝ) * τ ^ 2 ≤ M (ξ 0 ω) ^ 2 := by
                calc (n : ℝ) * τ ^ 2 = (τ * Real.sqrt n) ^ 2 := by
                      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
                  _ ≤ _ := by gcongr
              rw [hX, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
              exact ENNReal.ofReal_le_ofReal h2
            have hτ' : ENNReal.ofReal (τ ^ 2) ≠ 0 := by
              simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
            have hint : ∀ n : ℕ, (n : ENNReal) * ENNReal.ofReal (τ ^ 2) * μ (S n) ≤ ∫⁻ ω in S n, X ω ∂μ := by
              intro n
              calc _ = ∫⁻ ω in S n, (n : ENNReal) * ENNReal.ofReal (τ ^ 2) ∂μ := by
                    rw [setLIntegral_const]
                _ ≤ _ := setLIntegral_mono hXm (hSX n)
            have hnS : ∀ n : ℕ, (n : ENNReal) * μ (S n) ≤ (∫⁻ ω in S n, X ω ∂μ) / ENNReal.ofReal (τ ^ 2) := by
              intro n
              rw [ENNReal.le_div_iff_mul_le (Or.inl hτ') (Or.inl ENNReal.ofReal_ne_top)]
              calc _ = (n : ENNReal) * ENNReal.ofReal (τ ^ 2) * μ (S n) := by ring
                _ ≤ _ := hint n
            have hS0 : Tendsto (μ ∘ S) atTop (𝓝 0) := by
              have hb : ∀ᶠ n : ℕ in atTop, μ (S n) ≤ (E / ENNReal.ofReal (τ ^ 2)) / (n : ENNReal) := by
                filter_upwards [eventually_gt_atTop 0] with n hn
                have hn0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
                rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n)), mul_comm]
                refine (hnS n).trans ?_
                gcongr
                exact setLIntegral_le_lintegral _ _
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ (Eventually.of_forall fun _ => zero_le) hb
              have := ENNReal.Tendsto.const_div (a := E / ENNReal.ofReal (τ ^ 2)) ENNReal.tendsto_nat_nhds_top
                (Or.inr (ENNReal.div_ne_top hEfin hτ'))
              simpa using this
            have hlim := tendsto_setLIntegral_zero (μ := μ) (f := X) hEfin hS0
            have hlim2 : Tendsto (fun n => (∫⁻ ω in S n, X ω ∂μ) / ENNReal.ofReal (τ ^ 2)) atTop (𝓝 0) := by
              have := ENNReal.Tendsto.div_const hlim (b := ENNReal.ofReal (τ ^ 2)) (Or.inr hτ')
              simpa using this
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2 (fun _ => zero_le) hnS
          -- main
          rw [ENNReal.tendsto_nhds_zero]
          intro η hη
          by_cases hηtop : η = ⊤
          · exact Eventually.of_forall fun n => hηtop ▸ le_top
          have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
          -- choose κ
          obtain ⟨κ, hκ0, hκ1, hκE⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧
              E * ENNReal.ofReal (κ ^ 2 * ρ * (4 / δ ^ 2)) ≤ η / 2 := by
            have ht : Tendsto (fun κ : ℝ => E * ENNReal.ofReal (κ ^ 2 * ρ * (4 / δ ^ 2))) (𝓝[>] 0) (𝓝 0) := by
              have h1 : Tendsto (fun κ : ℝ => ENNReal.ofReal (κ ^ 2 * ρ * (4 / δ ^ 2))) (𝓝 0) (𝓝 0) := by
                have hc : Continuous (fun κ : ℝ => ENNReal.ofReal (κ ^ 2 * ρ * (4 / δ ^ 2))) :=
                  ENNReal.continuous_ofReal.comp (by fun_prop)
                have := hc.tendsto 0
                simpa using this
              have := ENNReal.Tendsto.const_mul (a := E) (h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) (Or.inr hEfin)
              simpa using this
            have h2 := (ENNReal.tendsto_nhds_zero.1 ht) (η / 2) hη2
            have h3 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ∈ Set.Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
            obtain ⟨κ, hk1, hk2⟩ := (h2.and h3).exists
            exact ⟨κ, hk2.1, hk2.2.le, hk1⟩
          obtain ⟨K, hK0, hK⟩ := L2 κ hκ0 hκ1
          set τ : ℝ := δ / (4 * (K + 1)) with hτ
          have hτ0 : 0 < τ := by positivity
          have ht2 := (ENNReal.tendsto_nhds_zero.1 (htail τ hτ0)) (η / 2) hη2
          filter_upwards [ht2, eventually_gt_atTop 0] with n hn hnpos
          have hnR : (0:ℝ) < n := Nat.cast_pos.2 hnpos
          have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
          set A : Set Ω := {ω | ENNReal.ofReal (δ ^ 2 / 4) ≤
            ∑ i : Fin n, ENNReal.ofReal (κ ^ 2 * ρ * (n : ℝ)⁻¹) * ENNReal.ofReal (M (ξ i ω) ^ 2)} with hAdef
          set B : Fin n → Set Ω := fun i => {ω | τ * Real.sqrt n ≤ M (ξ i ω)} with hB
          have hsub : {ω | ∃ j : ι, δ < Real.sqrt (n : ℝ) *
                |uniformRemainder f ρ (fun i : Fin n => h j (ξ i ω))|} ⊆ A ∪ ⋃ i, B i := by
            rintro ω ⟨j, hj⟩
            by_contra hcon
            simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hcon
            obtain ⟨hcA, hcB⟩ := hcon
            have hMi : ∀ i : Fin n, M (ξ i ω) ≤ τ * Real.sqrt n := by
              intro i
              have := hcB i
              exact (not_le.1 this).le
            set z : Fin n → ℝ := fun i => h j (ξ i ω) with hz
            have hzM : ∀ i, |z i| ≤ M (ξ i ω) := fun i => henvelope j _
            have hzb : ∀ i, |z i| ≤ τ * Real.sqrt n := fun i => (hzM i).trans (hMi i)
            have hmean : |VarianceRegularization.Expansion.empMean z| ≤ τ * Real.sqrt n := by
              unfold VarianceRegularization.Expansion.empMean
              rw [abs_mul, abs_of_pos (inv_pos.2 hnR)]
              calc (n:ℝ)⁻¹ * |∑ i, z i| ≤ (n:ℝ)⁻¹ * ∑ i : Fin n, τ * Real.sqrt n := by
                    gcongr
                    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hzb i)
                _ = τ * Real.sqrt n := by
                    simp; field_simp
            have hb := hK n hnpos z (2 * (τ * Real.sqrt n)) (by positivity) (by
              intro i
              have h1 := abs_le.1 (hzb i)
              have h2 := abs_le.1 hmean
              rw [abs_le]
              constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
            have hK2 : K * (2 * (τ * Real.sqrt n)) / Real.sqrt n ≤ δ / 2 := by
              have e : K * (2 * (τ * Real.sqrt n)) / Real.sqrt n = 2 * K * τ := by field_simp
              rw [e, hτ]
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            have hvar : VarianceRegularization.Expansion.empVar z ≤ (n:ℝ)⁻¹ * ∑ i : Fin n, M (ξ i ω) ^ 2 := by
              unfold VarianceRegularization.Expansion.empVar
              have : (n:ℝ)⁻¹ * ∑ i, z i ^ 2 ≤ (n:ℝ)⁻¹ * ∑ i : Fin n, M (ξ i ω) ^ 2 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_pos.2 hnR).le
                exact sq_le_sq.2 (by rw [abs_of_nonneg (hMnonneg (ξ i ω))]; exact hzM i)
              linarith [sq_nonneg (VarianceRegularization.Expansion.empMean z)]
            have hlt : δ / 2 < κ * (Real.sqrt ρ * Real.sqrt (VarianceRegularization.Expansion.empVar z)) := by
              linarith
            have hsq : δ ^ 2 / 4 ≤ κ ^ 2 * ρ * (n:ℝ)⁻¹ * ∑ i : Fin n, M (ξ i ω) ^ 2 := by
              rw [← Real.sqrt_mul hρ] at hlt
              set v := (n:ℝ)⁻¹ * ∑ i : Fin n, M (ξ i ω) ^ 2 with hv
              have hv0 : 0 ≤ v := by positivity
              have hlt2 : δ / 2 < κ * Real.sqrt (ρ * v) :=
                hlt.trans_le (by gcongr)
              calc δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
                _ ≤ (κ * Real.sqrt (ρ * v)) ^ 2 := by gcongr
                _ = κ ^ 2 * (ρ * v) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
                _ = _ := by rw [hv]; ring
            apply hcA
            change ENNReal.ofReal (δ ^ 2 / 4) ≤ ∑ i : Fin n, ENNReal.ofReal (κ ^ 2 * ρ * (n : ℝ)⁻¹) * ENNReal.ofReal (M (ξ i ω) ^ 2)
            rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hsq
          have hAm : μ A ≤ η / 2 := by
            have hmi : ∀ i : Fin n, Measurable (fun ω => ENNReal.ofReal (κ ^ 2 * ρ * (n : ℝ)⁻¹) *
                ENNReal.ofReal (M (ξ i ω) ^ 2)) := fun i =>
              ((hM2m.comp (hξmeas i)).ennreal_ofReal).const_mul _
            have hmeas : Measurable (fun ω => ∑ i : Fin n, ENNReal.ofReal (κ ^ 2 * ρ * (n : ℝ)⁻¹) *
                ENNReal.ofReal (M (ξ i ω) ^ 2)) := by
              refine Finset.measurable_sum _ fun i _ => ?_
              exact ((hM2m.comp (hξmeas i)).ennreal_ofReal).const_mul _
            have h1 := mul_meas_ge_le_lintegral (μ := μ) hmeas (ENNReal.ofReal (δ ^ 2 / 4))
            rw [lintegral_finsetSum _ (fun (i : Fin n) _ => hmi i)] at h1
            have h2 : ∀ i : Fin n, ∫⁻ ω, ENNReal.ofReal (κ ^ 2 * ρ * (n : ℝ)⁻¹) *
                ENNReal.ofReal (M (ξ i ω) ^ 2) ∂μ = ENNReal.ofReal (κ ^ 2 * ρ * (n : ℝ)⁻¹) * E := by
              intro i
              have hm2 : Measurable (fun ω => ENNReal.ofReal (M (ξ i ω) ^ 2)) :=
                (hM2m.comp (hξmeas i)).ennreal_ofReal
              rw [lintegral_const_mul _ hm2, hEi]
            simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
            have h3 : (n : ENNReal) * (ENNReal.ofReal (κ ^ 2 * ρ * (n : ℝ)⁻¹) * E) =
                ENNReal.ofReal (κ ^ 2 * ρ) * E := by
              rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnR.le]
              congr 2; field_simp
            rw [h3] at h1
            have hd0 : ENNReal.ofReal (δ ^ 2 / 4) ≠ 0 := by
              simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
            have hA' : μ A ≤ ENNReal.ofReal (κ ^ 2 * ρ) * E / ENNReal.ofReal (δ ^ 2 / 4) := by
              rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
              exact h1
            refine hA'.trans (le_trans (le_of_eq ?_) hκE)
            rw [mul_comm _ E, mul_div_assoc, ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 2; field_simp
          have hBm : μ (⋃ i, B i) ≤ η / 2 := by
            refine (measure_iUnion_fintype_le _ _).trans ?_
            have h1 : ∀ i : Fin n, μ (B i) = μ {ω | τ * Real.sqrt n ≤ M (ξ 0 ω)} := by
              intro i
              exact ((hξident i).comp hM).measure_mem_eq (measurableSet_Ici (a := τ * Real.sqrt n))
            simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact hn
          calc _ ≤ μ (A ∪ ⋃ i, B i) := measure_mono hsub
            _ ≤ μ A + μ (⋃ i, B i) := measure_union_le _ _
            _ ≤ η / 2 + η / 2 := add_le_add hAm hBm
            _ = η := ENNReal.add_halves η
