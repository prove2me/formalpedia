-- Prove2me | solution 1 for BauerleRiederMDP.Indifference.iterated_entropy_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:14:43.86076+00:00
-- url     : https://prove2.me/submissions/6e9852d7-abc2-4503-85be-edbfe4a60855

import Mathlib
import Definitions.hex_25.hex_ab.Def_BauerleRiederMDP_Indifference_Market_Q
import Definitions.hex_5a.hex_29.Def_BauerleRiederMDP_Indifference_Market_toOnePeriod
import Theorems.hex_8a.hex_c4.Thm_MDPFinance_IndifferencePricing_one_period_indifference_solution
import Theorems.hex_79.hex_37.Thm_BauerleRiederMDP_Indifference_theorem_4_9_4
import Theorems.hex_dd.hex_c4.Thm_BauerleRiederMDP_Indifference_price_nonneg
import Theorems.hex_d5.hex_6e.Thm_BauerleRiederMDP_Indifference_eq_4_39

open MeasureTheory

namespace BauerleRiederMDP.Indifference.RMAux

open Market

noncomputable def mu (c : Fin 4 → ℝ) : Measure (Fin 4) :=
  ∑ k, ENNReal.ofReal (c k) • Measure.dirac k

instance (c : Fin 4 → ℝ) : IsFiniteMeasure (mu c) := ⟨by
  simp [mu, Measure.finsetSum_apply, Fin.sum_univ_four, ENNReal.add_lt_top]⟩

lemma integral_mu (c : Fin 4 → ℝ) (hc : ∀ k, 0 ≤ c k) (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂(mu c) = ∑ k, c k * f k := by
  unfold mu
  rw [integral_finsetSum_measure (fun k _ => by
    haveI : IsFiniteMeasure (ENNReal.ofReal (c k) • Measure.dirac k) := ⟨by simp⟩
    exact Integrable.of_finite)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc _)]

lemma setIntegral_mu (c : Fin 4 → ℝ) (hc : ∀ k, 0 ≤ c k) (f : Fin 4 → ℝ) (A : Set (Fin 4)) :
    ∫ ω in A, f ω ∂(mu c) = ∑ k, c k * A.indicator f k := by
  rw [← integral_indicator (MeasurableSet.of_discrete), integral_mu c hc]

lemma eq_of_ae_mu (c : Fin 4 → ℝ) (hc : ∀ k, 0 < c k) {f g : Fin 4 → ℝ}
    (h : f =ᵐ[mu c] g) (ω : Fin 4) : f ω = g ω := by
  by_contra hne
  have h0 : mu c {x | ¬ f x = g x} = 0 := ae_iff.1 h
  have : mu c {ω} ≤ mu c {x | ¬ f x = g x} :=
    measure_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; exact hne)
  have h1 : mu c {ω} ≠ 0 := by
    simp only [mu, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply,
      MeasurableSet.of_discrete, smul_eq_mul]
    rw [Ne, Finset.sum_eq_zero_iff]
    push Not
    exact ⟨ω, Finset.mem_univ _, by simp [hc ω]⟩
  exact h1 (le_antisymm (this.trans h0.le) bot_le)

/-- The atom average: the explicit version of the conditional expectation given `s R̃`. -/
noncomputable def avg (M : Market) (s : ℝ) (c f : Fin 4 → ℝ) (ω : Fin 4) : ℝ :=
  if s * M.Rt ω = s * M.u then (c 0 * f 0 + c 1 * f 1) / (c 0 + c 1)
  else (c 2 * f 2 + c 3 * f 3) / (c 2 + c 3)

lemma ud_ne (M : Market) : M.d ≠ M.u := (M.d_lt_one.trans M.one_lt_u).ne

lemma condExp_mu (M : Market) (c : Fin 4 → ℝ) (hc : ∀ k, 0 < c k) (s : ℝ) (hs : 0 < s)
    (f : Fin 4 → ℝ) (ω : Fin 4) :
    (mu c)[f | MeasurableSpace.comap (fun ω => s * M.Rt ω) inferInstance] ω = avg M s c f ω := by
  have hm : MeasurableSpace.comap (fun ω => s * M.Rt ω) (inferInstance : MeasurableSpace ℝ)
      ≤ (inferInstance : MeasurableSpace (Fin 4)) :=
    (measurable_of_finite (fun ω : Fin 4 => s * M.Rt ω)).comap_le
  have hsd : s * M.d ≠ s * M.u := by
    intro h; exact ud_ne M (mul_left_cancel₀ hs.ne' h)
  refine (eq_of_ae_mu c hc ?_ ω).symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ => Integrable.of_finite.integrableOn) ?_ ?_
  · intro A hA _
    obtain ⟨B, -, rfl⟩ := hA
    rw [setIntegral_mu c (fun k => (hc k).le), setIntegral_mu c (fun k => (hc k).le)]
    have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3
    by_cases h1 : s * M.u ∈ B <;> by_cases h2 : s * M.d ∈ B <;>
      simp [Fin.sum_univ_four, Set.indicator, Rt, avg, h1, h2, hsd, ud_ne M, hs.ne'] <;>
      field_simp <;> ring
  · have : (avg M s c f) = (fun y : ℝ => if y = s * M.u then (c 0 * f 0 + c 1 * f 1) / (c 0 + c 1)
        else (c 2 * f 2 + c 3 * f 3) / (c 2 + c 3)) ∘ (fun ω => s * M.Rt ω) := by
      funext ω; simp [avg]
    rw [this]
    refine (Measurable.comp ?_ (comap_measurable _)).aestronglyMeasurable
    exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const

lemma q_pos (M : Market) : 0 < M.q := by
  unfold Market.q
  have := M.d_lt_one; have := M.one_lt_u
  apply div_pos <;> linarith

lemma q_lt_one (M : Market) : M.q < 1 := by
  unfold Market.q
  have := M.d_lt_one; have := M.one_lt_u
  rw [div_lt_one (by linarith)]; linarith

lemma qWeight_pos (M : Market) (k : Fin 4) : 0 < M.qWeight k := by
  have hq := q_pos M; have hq1 := q_lt_one M
  have p0 := M.p_pos 0; have p1 := M.p_pos 1; have p2 := M.p_pos 2; have p3 := M.p_pos 3
  fin_cases k <;> simp [Market.qWeight] <;> apply mul_pos <;> (try linarith) <;>
    apply div_pos <;> linarith

lemma Q_eq (M : Market) : M.Q = mu M.qWeight := rfl
lemma P_eq (M : Market) : M.P = mu M.p := rfl

lemma qsum01 (M : Market) : M.qWeight 0 + M.qWeight 1 = M.q := by
  have p0 := M.p_pos 0; have p1 := M.p_pos 1
  simp [Market.qWeight]; field_simp

lemma qsum23 (M : Market) : M.qWeight 2 + M.qWeight 3 = 1 - M.q := by
  have p0 := M.p_pos 2; have p1 := M.p_pos 3
  simp [Market.qWeight]; field_simp

lemma q_eq (M : Market) : M.q * M.u + (1 - M.q) * M.d = 1 := by
  unfold Market.q
  have := M.d_lt_one; have := M.one_lt_u
  have : M.u - M.d ≠ 0 := by linarith
  field_simp; ring

/-- On the two atoms the `ℚ`-average equals the `ℙ`-average. -/
lemma avg_Q_eq_P (M : Market) (s : ℝ) (f : Fin 4 → ℝ) (ω : Fin 4) :
    avg M s M.qWeight f ω = avg M s M.p f ω := by
  have hq := q_pos M; have hq1 := q_lt_one M
  have p0 := M.p_pos 0; have p1 := M.p_pos 1; have p2 := M.p_pos 2; have p3 := M.p_pos 3
  have : (1 - M.q) ≠ 0 := by linarith
  unfold avg; split_ifs
  · simp [Market.qWeight]; field_simp
  · simp [Market.qWeight]; field_simp

open Market

/-- The one-period price for a claim that is nonnegative at the four reachable points. -/
lemma price_iff (M : Market) (s ŝ : ℝ) (hs : 0 < s) (hŝ : 0 < ŝ) (h : ℝ → ℝ → ℝ)
    (hpos : ∀ ω, 0 ≤ h (s * M.Rt ω) (ŝ * M.Rh ω)) (w : ℝ) :
    M.toOnePeriod.IsIndifferencePrice h s ŝ w ↔
      w = M.q / M.γ * Real.log (M.toOnePeriod.hu h s ŝ / (M.p 0 + M.p 1)) +
        (1 - M.q) / M.γ * Real.log (M.toOnePeriod.hd h s ŝ / (M.p 2 + M.p 3)) := by
  set O := M.toOnePeriod with hO
  set h' : ℝ → ℝ → ℝ := fun a b => max (h a b) 0 with hh'
  have hh'0 : ∀ a b, 0 ≤ h' a b := fun a b => le_max_right _ _
  have hagree : ∀ ω, h' (s * M.Rt ω) (ŝ * M.Rh ω) = h (s * M.Rt ω) (ŝ * M.Rh ω) :=
    fun ω => max_eq_left (hpos ω)
  have hV : ∀ x, O.V0 h' x s ŝ = O.V0 h x s ŝ := by
    intro x
    simp only [hO, MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.V0]
    congr 1; funext a; congr 1; funext ω
    show -Real.exp (-M.γ * x - M.γ * a * (M.Rt ω - 1) + M.γ * h' (s * M.Rt ω) (ŝ * M.Rh ω)) =
      -Real.exp (-M.γ * x - M.γ * a * (M.Rt ω - 1) + M.γ * h (s * M.Rt ω) (ŝ * M.Rh ω))
    rw [hagree]
  have hu' : O.hu h' s ŝ = O.hu h s ŝ := by
    have h0 := hagree 0; have h1 := hagree 1
    simp only [Market.Rt, Market.Rh] at h0 h1
    simp only [hO, MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.hu,
      MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.htilde]
    show _ * Real.exp (M.γ * h' (s * M.u) (ŝ * M.uhat)) + _ * Real.exp (M.γ * h' (s * M.u) (ŝ * M.dhat))
      = _ * Real.exp (M.γ * h (s * M.u) (ŝ * M.uhat)) + _ * Real.exp (M.γ * h (s * M.u) (ŝ * M.dhat))
    simp only [Matrix.cons_val] at h0 h1
    rw [h0, h1]
  have hd' : O.hd h' s ŝ = O.hd h s ŝ := by
    have h0 := hagree 2; have h1 := hagree 3
    simp only [Market.Rt, Market.Rh] at h0 h1
    simp only [hO, MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.hd,
      MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.htilde]
    show _ * Real.exp (M.γ * h' (s * M.d) (ŝ * M.uhat)) + _ * Real.exp (M.γ * h' (s * M.d) (ŝ * M.dhat))
      = _ * Real.exp (M.γ * h (s * M.d) (ŝ * M.uhat)) + _ * Real.exp (M.γ * h (s * M.d) (ŝ * M.dhat))
    simp only [Matrix.cons_val] at h0 h1
    rw [h0, h1]
  have hthm := fun x => MDPFinance.IndifferencePricing.one_period_indifference_solution O h' hh'0 x s ŝ hs hŝ
  set w0 := M.q / M.γ * Real.log (O.hu h s ŝ / (M.p 0 + M.p 1)) +
        (1 - M.q) / M.γ * Real.log (O.hd h s ŝ / (M.p 2 + M.p 3)) with hw0
  have hw0' : O.IsIndifferencePrice h s ŝ w0 := by
    have := (hthm 0).2
    rw [hu', hd'] at this
    intro x
    rw [this x, hV]
    rfl
  -- the constant of part a)
  set C := (O.hu h s ŝ / O.qrn) ^ O.qrn * (O.hd h s ŝ / (1 - O.qrn)) ^ (1 - O.qrn) with hC
  have hVf : ∀ x, O.V0 h x s ŝ = -Real.exp (-M.γ * x) * C := by
    intro x; rw [← hV, (hthm x).1, hu', hd', hC, mul_assoc]; rfl
  have hq := q_pos M; have hq1 := q_lt_one M
  have hupos : 0 < O.hu h s ŝ := by
    simp only [hO, MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.hu,
      MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.htilde]
    have := M.p_pos 0; have := M.p_pos 1
    show 0 < M.p 0 * _ + M.p 1 * _
    positivity
  have hdpos : 0 < O.hd h s ŝ := by
    simp only [hO, MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.hd,
      MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.htilde]
    have := M.p_pos 2; have := M.p_pos 3
    show 0 < M.p 2 * _ + M.p 3 * _
    positivity
  have hCpos : 0 < C := by
    have e1 : O.qrn = M.q := rfl
    rw [hC, e1]
    apply mul_pos <;> apply Real.rpow_pos_of_pos <;> apply div_pos <;> linarith
  constructor
  · intro hw
    have a := hw 0
    have b := hw0' 0
    rw [a, hVf, hVf] at b
    have := M.γ_pos
    have e : Real.exp (-M.γ * (0 + w)) = Real.exp (-M.γ * (0 + w0)) := by
      simp only [neg_mul, neg_inj] at b
      have := mul_right_cancel₀ hCpos.ne' b
      simpa only [neg_mul] using this
    have := Real.exp_injective e
    have hγ := M.γ_pos.ne'
    have : -M.γ * w = -M.γ * w0 := by simpa using this
    exact mul_left_cancel₀ (neg_ne_zero.2 hγ) this
  · rintro rfl; exact hw0'

lemma condExp_exp_eval (M : Market) (s : ℝ) (hs : 0 < s) (F : Fin 4 → ℝ) (ω : Fin 4) :
    (M.Q[F | MeasurableSpace.comap (fun ω' => s * M.Rt ω') inferInstance]) ω
      = avg M s M.p F ω := by
  rw [Q_eq, condExp_mu M _ (qWeight_pos M) s hs, avg_Q_eq_P]

lemma integral_log_avg (M : Market) (s : ℝ) (hs : 0 < s) (F : Fin 4 → ℝ) :
    ∫ ω, Real.log (avg M s M.p F ω) ∂M.Q =
      M.q * Real.log ((M.p 0 * F 0 + M.p 1 * F 1) / (M.p 0 + M.p 1)) +
      (1 - M.q) * Real.log ((M.p 2 * F 2 + M.p 3 * F 3) / (M.p 2 + M.p 3)) := by
  have hsd : s * M.d ≠ s * M.u := by
    intro h; exact ud_ne M (mul_left_cancel₀ hs.ne' h)
  rw [Q_eq, integral_mu _ (fun k => (qWeight_pos M k).le)]
  simp only [Fin.sum_univ_four, avg, Market.Rt]
  simp [hsd]
  rw [← qsum23, ← qsum01]; ring


open BauerleRiederMDP.Indifference in
theorem remark_price_part1 (M : Market) (s ŝ : ℝ) (hs : 0 < s) (hŝ : 0 < ŝ) :
    (∀ h : ℝ → ℝ → ℝ, (∀ ω, 0 ≤ h (s * M.Rt ω) (ŝ * M.Rh ω)) → ∀ w : ℝ,
      M.toOnePeriod.IsIndifferencePrice h s ŝ w ↔
        w = 1 / M.γ * ∫ ω, Real.log
          ((M.Q[fun ω' => Real.exp (M.γ * h (s * M.Rt ω') (ŝ * M.Rh ω')) |
            MeasurableSpace.comap (fun ω' => s * M.Rt ω') inferInstance]) ω) ∂M.Q) ∧
    (∀ k : ℝ → ℝ, (∀ ω, 0 ≤ k (s * M.Rt ω)) → ∀ w : ℝ,
      M.toOnePeriod.IsIndifferencePrice (fun s₁ _ => k s₁) s ŝ w ↔
        w = ∫ ω, k (s * M.Rt ω) ∂M.Q) := by
  have hγ := M.γ_pos
  constructor
  · intro h hpos w
    rw [price_iff M s ŝ hs hŝ h hpos w]
    have e : (fun ω => Real.log ((M.Q[fun ω' => Real.exp (M.γ * h (s * M.Rt ω') (ŝ * M.Rh ω')) |
            MeasurableSpace.comap (fun ω' => s * M.Rt ω') inferInstance]) ω)) =
        fun ω => Real.log (avg M s M.p (fun ω' => Real.exp (M.γ * h (s * M.Rt ω') (ŝ * M.Rh ω'))) ω) := by
      funext ω; rw [condExp_exp_eval M s hs]
    rw [e, integral_log_avg M s hs]
    simp only [MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.hu,
      MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.hd,
      MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.htilde]
    simp only [Market.Rt, Market.Rh]
    constructor <;> intro hw <;> rw [hw] <;> simp [Market.toOnePeriod] <;> field_simp
  · intro k hk w
    rw [price_iff M s ŝ hs hŝ (fun s₁ _ => k s₁) hk w]
    rw [Q_eq, integral_mu _ (fun k => (qWeight_pos M k).le)]
    simp only [MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.hu,
      MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.hd,
      MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.htilde]
    have e1 : (M.toOnePeriod.p1 * Real.exp (M.γ * k (s * M.u)) + M.toOnePeriod.p2 *
        Real.exp (M.γ * k (s * M.u))) / (M.p 0 + M.p 1) = Real.exp (M.γ * k (s * M.u)) := by
      have := M.p_pos 0; have := M.p_pos 1
      show (M.p 0 * _ + M.p 1 * _) / _ = _
      field_simp
    have e2 : (M.toOnePeriod.p3 * Real.exp (M.γ * k (s * M.d)) + M.toOnePeriod.p4 *
        Real.exp (M.γ * k (s * M.d))) / (M.p 2 + M.p 3) = Real.exp (M.γ * k (s * M.d)) := by
      have := M.p_pos 2; have := M.p_pos 3
      show (M.p 2 * _ + M.p 3 * _) / _ = _
      field_simp
    have eu : M.toOnePeriod.u = M.u := rfl
    have ed : M.toOnePeriod.d = M.d := rfl
    have eg : M.toOnePeriod.γ = M.γ := rfl
    rw [eu, ed, eg, e1, e2, Real.log_exp, Real.log_exp]
    simp only [Fin.sum_univ_four, Market.Rt]
    simp
    have h01 := qsum01 M; have h23 := qsum23 M
    have e3 : M.q / M.γ * (M.γ * k (s * M.u)) + (1 - M.q) / M.γ * (M.γ * k (s * M.d)) =
        M.qWeight 0 * k (s * M.u) + M.qWeight 1 * k (s * M.u) + M.qWeight 2 * k (s * M.d) +
          M.qWeight 3 * k (s * M.d) := by
      rw [← h23, ← h01]; field_simp; ring
    rw [e3]

lemma V0_eq (M : Market) (s ŝ : ℝ) (g : ℝ → ℝ → ℝ) (x : ℝ) :
    M.toOnePeriod.V0 g x s ŝ = -Real.exp (-M.γ * x) * ⨅ a : ℝ, ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) *
      Real.exp (M.γ * g (s * M.Rt ω) (ŝ * M.Rh ω)) ∂M.P := by
  rw [Real.mul_iInf_of_nonpos (by have := Real.exp_pos (-M.γ * x); linarith)]
  unfold MDPFinance.IndifferencePricing.OnePeriodIndifferenceMarket.V0
  congr 1; funext a
  rw [← integral_const_mul]
  congr 1; funext ω
  show -Real.exp (-M.γ * x - M.γ * a * (M.Rt ω - 1) + M.γ * g (s * M.Rt ω) (ŝ * M.Rh ω)) = _
  rw [show -M.γ * x - M.γ * a * (M.Rt ω - 1) + M.γ * g (s * M.Rt ω) (ŝ * M.Rh ω) =
      (-M.γ * x) + (-M.γ * a * (M.Rt ω - 1)) + M.γ * g (s * M.Rt ω) (ŝ * M.Rh ω) by ring,
    Real.exp_add, Real.exp_add]
  ring

end BauerleRiederMDP.Indifference.RMAux

open BauerleRiederMDP.Indifference BauerleRiederMDP.Indifference.RMAux

theorem solution (M : Market) (hdhat : 0 ≤ M.dhat) (N : ℕ) (H : Claim) (n : ℕ)
    (hn : n < N) (s ŝ : ℝ) (hs : 0 < s) (hŝ : 0 < ŝ) :
    M.indifferencePrice N H n s ŝ = 1 / M.γ * ∫ ω, Real.log
      ((M.Q[fun ω' => Real.exp (M.γ *
          M.indifferencePrice N H (n + 1) (s * M.Rt ω') (ŝ * M.Rh ω')) |
        MeasurableSpace.comap (fun ω' => s * M.Rt ω') inferInstance]) ω) ∂M.Q := by
  obtain ⟨-, -, h3, -, h5, -⟩ := theorem_4_9_4 M hdhat N H
  have hv : 0 < M.v := (eq_4_39 M).2
  have hγ := M.γ_pos
  have hRt : ∀ ω, 0 < M.Rt ω := by
    have := M.d_pos; have := M.one_lt_u
    intro ω; fin_cases ω <;> simp [Market.Rt] <;> linarith
  have hRh : ∀ ω, 0 ≤ M.Rh ω := by
    have := M.dhat_lt_uhat
    intro ω; fin_cases ω <;> simp [Market.Rh] <;> linarith
  have hp1 : ∀ ω, 0 ≤ s * M.Rt ω := fun ω => mul_nonneg hs.le (hRt ω).le
  have hp2 : ∀ ω, 0 ≤ ŝ * M.Rh ω := fun ω => mul_nonneg hŝ.le (hRh ω)
  set k : ℝ → ℝ → ℝ := fun s' ŝ' => M.indifferencePrice N H (n + 1) s' ŝ' with hk
  have hk0 : ∀ ω, 0 ≤ k (s * M.Rt ω) (ŝ * M.Rh ω) := fun ω =>
    (price_nonneg M hdhat N H (n + 1) hn _ _ (hp1 ω) (hp2 ω)).2.2
  have hexpk : ∀ ω, Real.exp (M.γ * k (s * M.Rt ω) (ŝ * M.Rh ω)) =
      M.dseq N H (n + 1) (s * M.Rt ω) (ŝ * M.Rh ω) / M.v ^ (N - (n + 1)) := by
    intro ω
    obtain ⟨hle, hpos, -⟩ := price_nonneg M hdhat N H (n + 1) hn _ _ (hp1 ω) (hp2 ω)
    have hD : 0 < M.dseq N H (n + 1) (s * M.Rt ω) (ŝ * M.Rh ω) / M.v ^ (N - (n + 1)) :=
      div_pos (lt_of_lt_of_le hpos hle) hpos
    simp only [hk]
    rw [(h5 (n + 1) hn _ _ (hp1 ω) (hp2 ω)).2]
    rw [show M.γ * (1 / M.γ * Real.log (M.dseq N H (n + 1) (s * M.Rt ω) (ŝ * M.Rh ω) /
        M.v ^ (N - (n + 1)))) = Real.log (M.dseq N H (n + 1) (s * M.Rt ω) (ŝ * M.Rh ω) /
        M.v ^ (N - (n + 1))) by field_simp]
    exact Real.exp_log hD
  obtain ⟨hdle, hvpos, -⟩ := price_nonneg M hdhat N H n hn.le s ŝ hs.le hŝ.le
  have hdpos : 0 < M.dseq N H n s ŝ := lt_of_lt_of_le hvpos hdle
  have hprice : M.toOnePeriod.IsIndifferencePrice k s ŝ (M.indifferencePrice N H n s ŝ) := by
    intro x
    rw [V0_eq, V0_eq]
    have e0 : (⨅ a : ℝ, ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) *
        Real.exp (M.γ * (fun _ _ => (0 : ℝ)) (s * M.Rt ω) (ŝ * M.Rh ω)) ∂M.P) = M.v := by
      simp only [mul_zero, Real.exp_zero, mul_one]; rfl
    have ek : (⨅ a : ℝ, ∫ ω, Real.exp (-M.γ * a * (M.Rt ω - 1)) *
        Real.exp (M.γ * k (s * M.Rt ω) (ŝ * M.Rh ω)) ∂M.P) =
        M.dseq N H n s ŝ / M.v ^ (N - (n + 1)) := by
      simp_rw [hexpk, mul_div_assoc', integral_div, div_eq_mul_inv]
      rw [← Real.iInf_mul_of_nonneg (inv_nonneg.2 (pow_pos hv _).le), ← h3 n hn s ŝ]
    rw [e0, ek, (h5 n hn.le s ŝ hs.le hŝ.le).2]
    have hNm : N - n = N - (n + 1) + 1 := by omega
    rw [hNm]
    set m := N - (n + 1)
    have hq : 0 < M.dseq N H n s ŝ / M.v ^ (m + 1) := div_pos hdpos (pow_pos hv _)
    rw [show -M.γ * (x + 1 / M.γ * Real.log (M.dseq N H n s ŝ / M.v ^ (m + 1))) =
        -M.γ * x + -Real.log (M.dseq N H n s ŝ / M.v ^ (m + 1)) by field_simp; ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hq]
    have := pow_pos hv m
    field_simp
    ring
  exact ((remark_price_part1 M s ŝ hs hŝ).1 k hk0 _).1 hprice
