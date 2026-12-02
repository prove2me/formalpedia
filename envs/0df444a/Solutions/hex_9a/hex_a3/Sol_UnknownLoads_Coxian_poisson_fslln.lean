-- Prove2me | solution 1 for UnknownLoads.Coxian.poisson_fslln
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:25:58.802794+00:00
-- url     : https://prove2.me/submissions/e1782a11-4e83-48c2-b284-01f370fdeca2

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess

open MeasureTheory ProbabilityTheory Filter Topology

namespace FSLLNAux

/-- Mean of the Poisson(1) law. -/
lemma integral_natCast_poissonMeasure_one :
    ∫ n, (n : ℝ) ∂(poissonMeasure 1) = 1 := by
  rw [integral_poissonMeasure]
  simp only [NNReal.coe_one, one_pow, smul_eq_mul]
  have h := hasSum_one_poissonMeasure 1
  simp only [NNReal.coe_one, one_pow] at h
  have h2 : HasSum (fun n : ℕ => Real.exp (-1) * 1 / ((n + 1 : ℕ).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))
      1 := by
    convert h using 1
    funext n
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have h3 := (hasSum_nat_add_iff (f := fun n : ℕ => Real.exp (-1) * 1 / (n.factorial : ℝ) * (n : ℝ)) 1).mp
    (by simpa using h2)
  simpa using h3.tsum_eq

lemma pathwise_fslln (f : ℝ → ℕ) (hmono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → f s ≤ f t)
    (hlim : Tendsto (fun k : ℕ => (f k : ℝ) / k) atTop (𝓝 1)) (T : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => (f ((n : ℝ) * t) : ℝ) / n) (fun t => t) atTop
      (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- pick δ with δ * (T+1) < ε / 2
  set δ : ℝ := min 1 (ε / (2 * (|T| + 1))) with hδdef
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδT : δ * |T| < ε / 2 := by
    have : δ ≤ ε / (2 * (|T| + 1)) := min_le_right _ _
    calc δ * |T| ≤ ε / (2 * (|T| + 1)) * |T| := by gcongr
      _ < ε / (2 * (|T| + 1)) * (|T| + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  -- eventually |f k - k| ≤ δ k
  have hK : ∀ᶠ k : ℕ in atTop, |(f k : ℝ) / k - 1| < δ := by
    have := (Metric.tendsto_nhds.mp hlim) δ hδpos
    simpa [Real.dist_eq] using this
  obtain ⟨K, hK⟩ := eventually_atTop.mp hK
  have hK' : ∀ k : ℕ, max K 1 ≤ k → |(f k : ℝ) - k| ≤ δ * k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
    have := hK k (le_trans (le_max_left _ _) hk)
    have hkpos : (0 : ℝ) < k := by linarith
    rw [show (f k : ℝ) - k = k * ((f k : ℝ) / k - 1) by field_simp]
    rw [abs_mul, abs_of_pos hkpos]
    nlinarith [abs_nonneg ((f k : ℝ) / k - 1)]
  set K1 : ℕ := max K 1
  set C : ℝ := (f K1 : ℝ) + K1 + 2
  -- bound for all x ≥ 0
  have hbound : ∀ x : ℝ, 0 ≤ x → |(f x : ℝ) - x| ≤ δ * x + C := by
    intro x hx
    by_cases hxK : x ≤ K1
    · have h1 : (f x : ℝ) ≤ f K1 := by exact_mod_cast hmono hx hxK
      have h0 : (0 : ℝ) ≤ f x := by positivity
      rw [abs_le]; constructor <;> nlinarith
    · push Not at hxK
      set k : ℕ := ⌊x⌋₊ with hk
      have hkx : (k : ℝ) ≤ x := Nat.floor_le hx
      have hxk : x < k + 1 := Nat.lt_floor_add_one x
      have hKk : K1 ≤ k := by
        apply Nat.le_floor; exact hxK.le
      have hKk1 : K1 ≤ k + 1 := by omega
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hlo : (f k : ℝ) ≤ f x := by exact_mod_cast hmono hk0 hkx
      have hhi : (f x : ℝ) ≤ f ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hmono hx (by push_cast; linarith)
      have b1 := hK' k hKk
      have b2 := hK' (k + 1) hKk1
      rw [abs_le] at b1 b2 ⊢
      push_cast at b2 hhi
      have hC : (2 : ℝ) ≤ C := by
        have : (0 : ℝ) ≤ f K1 := by positivity
        have : (0 : ℝ) ≤ K1 := by positivity
        linarith
      have m1 := mul_le_mul_of_nonneg_left hxk.le hδpos.le
      have m2 := mul_le_mul_of_nonneg_left hkx hδpos.le
      constructor <;> nlinarith
  -- now conclude
  have hev : ∀ᶠ n : ℕ in atTop, C / n < ε / 2 := by
    have : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    exact (this.eventually (gt_mem_nhds (by linarith)))
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  intro t ht
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg hnpos.le ht.1
  have hb := hbound _ hnt
  rw [Real.dist_eq]
  have : t - (f ((n : ℝ) * t) : ℝ) / n = -(((f ((n : ℝ) * t) : ℝ) - n * t) / n) := by
    field_simp; ring
  rw [this, abs_neg, abs_div, abs_of_pos hnpos]
  have htT : t ≤ |T| := ht.2.trans (le_abs_self T)
  calc |(f ((n : ℝ) * t) : ℝ) - n * t| / n ≤ (δ * (n * t) + C) / n := by gcongr
    _ = δ * t + C / n := by field_simp
    _ ≤ δ * |T| + C / n := by gcongr
    _ < ε := by linarith

lemma integrable_natCast_poissonMeasure_one :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure 1) := by
  rw [integrable_poissonMeasure_iff]
  have h := hasSum_one_poissonMeasure 1
  simp only [NNReal.coe_one, one_pow] at h
  have h2 : Summable (fun n : ℕ => Real.exp (-1) * 1 / ((n + 1 : ℕ).factorial : ℝ) *
      ‖((n + 1 : ℕ) : ℝ)‖) := by
    refine h.summable.congr (fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Nat.factorial_succ]
    push_cast
    field_simp
  have h3 := (summable_nat_add_iff (f := fun n : ℕ => Real.exp (-1) * 1 / ((n.factorial : ℕ) : ℝ) *
      ‖((n : ℕ) : ℝ)‖) 1).mp h2
  simpa using h3

/-- The unit increment `N(k+1) - N(k)`. -/
def unitIncr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) (k : ℕ) (ω : Ω) : ℕ :=
  N.count ((k : ℝ) + 1) ω - N.count (k : ℝ) ω

lemma unitIncr_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) (k : ℕ) : Measurable (unitIncr N k) :=
  (N.measurable _).sub (N.measurable _)

lemma unitIncr_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) (k : ℕ) :
    Measure.map (unitIncr N k) P = poissonMeasure 1 := by
  have := N.incrementLaw (k : ℝ) ((k : ℝ) + 1) (by positivity) (by linarith)
  unfold unitIncr
  rw [this]
  congr 1
  apply Subtype.ext
  simp

/-- Strong law of large numbers for a unit-rate Poisson process along the integers. -/
lemma poisson_slln_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => (N.count k ω : ℝ) / k) atTop (𝓝 1) := by
  have hprob := N.prob
  let X : ℕ → Ω → ℝ := fun k => (fun n : ℕ => (n : ℝ)) ∘ unitIncr N k
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := by
    intro i
    have hD : IdentDistrib (unitIncr N i) (unitIncr N 0) P P :=
      { aemeasurable_fst := (unitIncr_measurable N i).aemeasurable
        aemeasurable_snd := (unitIncr_measurable N 0).aemeasurable
        map_eq := by rw [unitIncr_law, unitIncr_law] }
    exact hD.comp measurable_from_nat
  have hint : Integrable (X 0) P := by
    have : Integrable (fun n : ℕ => (n : ℝ)) (Measure.map (unitIncr N 0) P) := by
      rw [unitIncr_law]; exact integrable_natCast_poissonMeasure_one
    exact this.comp_measurable (unitIncr_measurable N 0)
  have hmean : ∫ ω, X 0 ω ∂P = 1 := by
    have : ∫ ω, X 0 ω ∂P = ∫ n, (n : ℝ) ∂(Measure.map (unitIncr N 0) P) := by
      rw [integral_map (unitIncr_measurable N 0).aemeasurable (by fun_prop)]
      rfl
    rw [this, unitIncr_law, integral_natCast_poissonMeasure_one]
  have hindep : Pairwise (fun i j => IndepFun (X i) (X j) P) := by
    intro i j hij
    let m := max i j + 1
    let t : Fin (m + 1) → ℝ := fun k => (k : ℝ)
    have hI := N.independent m t (by simp [t]) (by
      intro k; simp [t])
    have hi : i < m := Nat.lt_succ_of_le (le_max_left _ _)
    have hj : j < m := Nat.lt_succ_of_le (le_max_right _ _)
    have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ := by simpa using hij
    have h1 := hI.indepFun hne
    have hc : Measurable (fun n : ℕ => (n : ℝ)) := measurable_from_nat
    have h2 := h1.comp hc hc
    have e : ∀ k (hk : k < m), (fun ω => N.count (t (Fin.succ ⟨k, hk⟩)) ω -
        N.count (t (Fin.castSucc ⟨k, hk⟩)) ω) = unitIncr N k := by
      intro k hk; funext ω; simp [t, unitIncr]
    rw [e i hi, e j hj] at h2
    exact h2
  have hslln := strong_law_ae X hint hindep hident
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, X i ω = (N.count (n : ℝ) ω : ℝ) := by
    intro n
    induction n with
    | zero => simp [N.zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hm := N.mono ω (s := (n : ℝ)) (t := (n : ℝ) + 1) (by positivity) (by linarith)
      simp only [X, unitIncr, Function.comp]
      push_cast [hm]
      ring
  refine hω.congr (fun n => ?_)
  rw [hsum, smul_eq_mul, div_eq_inv_mul]

/-- Functional strong law of large numbers for a unit-rate Poisson process: almost surely,
for every horizon `T`, `N(n t)/n → t` uniformly over `t ∈ [0, T]`. -/
theorem poisson_fslln_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (t : ℝ) => (N.count ((n : ℝ) * t) ω : ℝ) / n) (fun t => t) atTop
      (Set.Icc 0 T) := by
  filter_upwards [poisson_slln_nat N] with ω hω T
  exact pathwise_fslln (fun t => N.count t ω) (fun hs hst => N.mono ω hs hst) hω T

end FSLLNAux

open FSLLNAux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (t : ℝ) => (N.count ((n : ℝ) * t) ω : ℝ) / n) (fun t => t) atTop
      (Set.Icc 0 T) :=
  poisson_fslln_aux N
