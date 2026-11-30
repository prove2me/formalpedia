-- Prove2me | solution 1 for BauerleRiederMDP.Indifference.remark_4_9_3_measure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:10:50.364234+00:00
-- url     : https://prove2.me/submissions/f101f11d-39e5-4665-8d77-f84e70dce8e9

import Mathlib
import Definitions.hex_25.hex_ab.Def_BauerleRiederMDP_Indifference_Market_Q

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

end BauerleRiederMDP.Indifference.RMAux

open BauerleRiederMDP.Indifference BauerleRiederMDP.Indifference.RMAux

theorem solution (M : Market) :
    IsProbabilityMeasure M.Q ∧
    (∀ s : ℝ, ∫ ω, s * M.Rt ω ∂M.Q = s) ∧
    (∀ s ŝ : ℝ, 0 < s → 0 < ŝ → ∀ B : Set ℝ, B ⊆ {ŝ * M.dhat, ŝ * M.uhat} →
      M.Q[({ω | ŝ * M.Rh ω ∈ B} : Set (Fin 4)).indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω => s * M.Rt ω) inferInstance] =ᵐ[M.P]
        M.P[({ω | ŝ * M.Rh ω ∈ B} : Set (Fin 4)).indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω => s * M.Rt ω) inferInstance]) ∧
    (∀ q' : ℝ, q' * M.u + (1 - q') * M.d = 1 →
      q' = M.q ∧ M.Q {0, 1} = ENNReal.ofReal q' ∧ M.Q {2, 3} = ENNReal.ofReal (1 - q')) := by
  have hq := q_pos M; have hq1 := q_lt_one M
  have hw := qWeight_pos M
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · rw [Q_eq]
    simp only [mu, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply,
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hw k).le)]
    rw [show (∑ k, M.qWeight k) = 1 by rw [Fin.sum_univ_four]; linarith [qsum01 M, qsum23 M]]
    simp
  · intro s
    rw [Q_eq, integral_mu _ (fun k => (hw k).le)]
    simp only [Fin.sum_univ_four, Market.Rt]
    simp
    have := q_eq M
    have e : M.qWeight 0 * (s * M.u) + M.qWeight 1 * (s * M.u) + M.qWeight 2 * (s * M.d) +
        M.qWeight 3 * (s * M.d) = s * ((M.qWeight 0 + M.qWeight 1) * M.u +
          (M.qWeight 2 + M.qWeight 3) * M.d) := by ring
    rw [e, qsum01, qsum23, this, mul_one]
  · intro s ŝ hs _ B _
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Q_eq, P_eq, condExp_mu M _ hw s hs, condExp_mu M _ M.p_pos s hs, avg_Q_eq_P]
  · intro q' hq'
    have hud : M.u - M.d ≠ 0 := by have := M.d_lt_one; have := M.one_lt_u; linarith
    have e : q' = M.q := by
      unfold Market.q; field_simp; linarith
    subst e
    refine ⟨rfl, ?_, ?_⟩
    · rw [Q_eq, ← qsum01]
      simp only [mu, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply,
        MeasurableSet.of_discrete, smul_eq_mul]
      rw [ENNReal.ofReal_add (hw 0).le (hw 1).le]
      simp [Fin.sum_univ_four, Set.indicator]
    · rw [Q_eq, ← qsum23]
      simp only [mu, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply,
        MeasurableSet.of_discrete, smul_eq_mul]
      rw [ENNReal.ofReal_add (hw 2).le (hw 3).le]
      simp [Fin.sum_univ_four, Set.indicator]

