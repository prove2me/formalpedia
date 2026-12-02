-- Prove2me | solution 1 for MohriFoML.OnlineToBatch.azuma_inequality
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:11:57.572675+00:00
-- url     : https://prove2.me/submissions/822e6c06-e7ab-409e-818e-a7dc31b6e88b

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace MohriFoML.OnlineToBatch

open MeasureTheory ProbabilityTheory

/-- **Theorem D.7: Azuma's inequality (corrected: `E[V_1] = 0` added).**
Mohri, Rostamizadeh & Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018,
Appendix D, §D.6, p. 441 (PDF p. 458), Definition D.5 (martingale difference, (D.9)) and
Theorem D.7, inequalities (D.12)–(D.14).

Let `V_1, V_2, …` be a martingale difference sequence with respect to `X_1, X_2, …` (each `V_i` a
function of `X_1, …, X_i`, and `E[V_{i+1} | X_1, …, X_i] = 0`), with moreover `E[V_1] = 0`. Assume
that for every `i` there are a constant `c_i ≥ 0` and a random variable `Z_i`, a function of
`X_1, …, X_{i−1}`, with `Z_i ≤ V_i ≤ Z_i + c_i`. Then for all `ε > 0` and all `m`,
`P[∑_{i=1}^m V_i ≥ ε] ≤ exp(−2ε² / ∑_{i=1}^m c_i²)` and
`P[∑_{i=1}^m V_i ≤ −ε] ≤ exp(−2ε² / ∑_{i=1}^m c_i²)`.

**Formalization Note.** Indices are 0-based: Lean's `V i`, `Z i`, `c i` are the book's `V_{i+1}`,
`Z_{i+1}`, `c_{i+1}`, and `∑ i ∈ Finset.range m` is the book's `∑_{i=1}^m`. "A function of
`X_1, …, X_i`" is measurability with respect to a filtration `ℱ` (the natural filtration of the
`X_i` is one instance): `V i` is `ℱ i`-measurable, `Z (i+1)` is `ℱ i`-measurable, and `Z 0`
(the book's `Z_1`, a function of no variables) is a constant. Each `V i` is integrable, so the
conditional expectations in (D.9) are the genuine ones. The hypothesis `∫ V 0 = 0` is a
correction: as printed (Definition D.5 only centres `V_{i+1}` for `i > 0`) the theorem is false,
e.g. `m = 1`, `V_1 ≡ 1`, `Z_1 ≡ 0`, `c_1 = 1`, `ε = 1` gives `P[V_1 ≥ 1] = 1 > e^{−2}`. When
`∑ c_i² = 0` Lean's `x / 0 = 0` makes the bound `exp 0 = 1`, which holds trivially. -/
theorem _root_.solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (V Z : ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (hV_adapted : StronglyAdapted ℱ V)
    (hV_int : ∀ i, Integrable (V i) μ)
    (hV_zero : ∫ ω, V 0 ω ∂μ = 0)
    (hV_mds : ∀ i, μ[V (i + 1) | ℱ i] =ᵐ[μ] 0)
    (hZ_zero : ∃ z₀ : ℝ, ∀ ω, Z 0 ω = z₀)
    (hZ_pred : ∀ i, StronglyMeasurable[ℱ i] (Z (i + 1)))
    (hc : ∀ i, 0 ≤ c i)
    (hlow : ∀ i ω, Z i ω ≤ V i ω) (hup : ∀ i ω, V i ω ≤ Z i ω + c i) :
    ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
      μ.real {ω | ε ≤ ∑ i ∈ Finset.range m, V i ω}
          ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ Finset.range m, c i ^ 2) ∧
        μ.real {ω | ∑ i ∈ Finset.range m, V i ω ≤ -ε}
          ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ Finset.range m, c i ^ 2)  := by
  classical
  have twopt : ∀ (p c t : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ c →
      (1 - p) * Real.exp (t * (-p * c)) + p * Real.exp (t * ((1 - p) * c)) ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
    intro p c t hp0 hp1 hc
    let ν : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac (-p * c) + ENNReal.ofReal p • Measure.dirac ((1 - p) * c)
    haveI : IsProbabilityMeasure ν := by
      constructor
      simp only [ν, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hp0]
      simp
    have hint : ∀ g : ℝ → ℝ, ∫ x, g x ∂ν = (1 - p) * g (-p * c) + p * g ((1 - p) * c) := by
      intro g
      simp only [ν]
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      · simp [ENNReal.toReal_ofReal, hp0, show 0 ≤ 1 - p by linarith, smul_eq_mul]
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
    have hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (-p * c) ((1 - p) * c) := by
      simp only [ν]
      rw [ae_add_measure_iff]
      constructor
      · apply Measure.ae_smul_measure
        rw [ae_dirac_iff (by exact measurableSet_Icc)]
        constructor <;> nlinarith
      · apply Measure.ae_smul_measure
        rw [ae_dirac_iff (by exact measurableSet_Icc)]
        constructor <;> nlinarith
    have hmean : ∫ x, (fun x : ℝ => x) x ∂ν = 0 := by
      rw [hint (fun x => x)]; ring
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := fun x : ℝ => x) (μ := ν)
      measurable_id.aemeasurable hsupp (by simpa using hmean)
    have := hsg.mgf_le t
    unfold ProbabilityTheory.mgf at this
    rw [hint (fun x => Real.exp (t * x))] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    have e : (((‖(1 - p) * c - -p * c‖₊ / 2) ^ 2 : NNReal) : ℝ) = (c / 2) ^ 2 := by
      have h1 : (1 - p) * c - -p * c = c := by ring
      rw [h1]
      push_cast
      rw [Real.norm_of_nonneg hc]
    rw [e]; ring
  have lin : ∀ (l x t c : ℝ), 0 ≤ c → l ≤ x → x ≤ l + c →
      Real.exp (t * x) ≤ (Real.exp (t * l) - (Real.exp (t * (l + c)) - Real.exp (t * l)) / c * l)
        + (Real.exp (t * (l + c)) - Real.exp (t * l)) / c * x := by
    intro l x t c hc hl hu
    rcases hc.eq_or_lt with h0 | hpos
    · subst h0
      have : x = l := le_antisymm (by linarith) hl
      subst this
      simp
    · have hla0 : 0 ≤ (l + c - x) / c := div_nonneg (by linarith) hc
      have hla1 : 0 ≤ 1 - (l + c - x) / c := by
        rw [sub_nonneg, div_le_one hpos]; linarith
      have := convexOn_exp.2 (Set.mem_univ (t * l)) (Set.mem_univ (t * (l + c))) hla0 hla1 (by ring : (l + c - x) / c + (1 - (l + c - x) / c) = 1)
      simp only [smul_eq_mul] at this
      have e1 : (l + c - x) / c * (t * l) + (1 - (l + c - x) / c) * (t * (l + c)) = t * x := by
        field_simp; ring
      rw [e1] at this
      refine this.trans (le_of_eq ?_)
      field_simp; ring
  have core : ∀ (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (V Zf : Ω → ℝ) (c : ℝ),
      Integrable V μ → Measurable[m] Zf → 0 ≤ c → μ[V | m] =ᵐ[μ] 0 → (∀ ω, Zf ω ≤ V ω) →
      (∀ ω, V ω ≤ Zf ω + c) →
      (∀ᵐ ω ∂μ, |V ω| ≤ c) ∧ ∀ t : ℝ, μ[fun ω => Real.exp (t * V ω) | m] ≤ᵐ[μ] fun _ => Real.exp (t ^ 2 * c ^ 2 / 8) := by
    intro m hm V Zf c hVi hZm hc hcond hlow hup
    letI : MeasurableSpace Ω := mΩ
    haveI : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
    have hZm' : Measurable Zf := hZm.mono hm le_rfl
    have hZi : Integrable Zf μ := by
      refine ((hVi.abs).add (integrable_const c)).mono' hZm'.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      have h1 := hlow ω
      have h2 := hup ω
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (V ω), neg_abs_le (V ω), le_abs_self (V ω)]
    have hW : Integrable (fun ω => Zf ω + c) μ := hZi.add (integrable_const c)
    have hZc : μ[Zf | m] = Zf := condExp_of_stronglyMeasurable hm hZm.stronglyMeasurable hZi
    have hWc : μ[fun ω => Zf ω + c | m] = fun ω => Zf ω + c :=
      condExp_of_stronglyMeasurable hm (hZm.stronglyMeasurable.add stronglyMeasurable_const) hW
    have h1 : ∀ᵐ ω ∂μ, Zf ω ≤ 0 := by
      have := condExp_mono (m := m) hZi hVi (Filter.Eventually.of_forall hlow)
      filter_upwards [this, hcond] with ω h1 h2
      rw [hZc] at h1
      simpa [h2] using h1
    have h2 : ∀ᵐ ω ∂μ, 0 ≤ Zf ω + c := by
      have := condExp_mono (m := m) hVi hW (Filter.Eventually.of_forall hup)
      filter_upwards [this, hcond] with ω h1 h2
      rw [hWc] at h1
      simpa [h2] using h1
    have hVb0 : ∀ᵐ ω ∂μ, |V ω| ≤ c := by
      filter_upwards [h1, h2] with ω a b
      have := hlow ω
      have := hup ω
      rw [abs_le]; constructor <;> linarith
    refine ⟨hVb0, fun t => ?_⟩
    set β : Ω → ℝ := fun ω => (Real.exp (t * (Zf ω + c)) - Real.exp (t * Zf ω)) / c with hβ
    set α : Ω → ℝ := fun ω => Real.exp (t * Zf ω) - β ω * Zf ω with hα
    have hZb : ∀ᵐ ω ∂μ, |Zf ω| ≤ c := by
      filter_upwards [h1, h2] with ω a b
      rw [abs_le]; constructor <;> linarith
    have hE : ∀ x : ℝ, |x| ≤ c → Real.exp (t * x) ≤ Real.exp (|t| * c) := by
      intro x hx
      apply Real.exp_le_exp.2
      calc t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul _ _
        _ ≤ |t| * c := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have hβm : Measurable β := by
      simp only [hβ]
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul (hZm'.add_const c))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul hZm'))).div_const c
    have hαm : Measurable α := by
      simp only [hα]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul hZm')).sub (hβm.mul hZm')
    have hβm' : Measurable[m] β := by
      simp only [hβ]
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul (hZm.add_const c))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul hZm))).div_const c
    have hαm' : Measurable[m] α := by
      simp only [hα]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul hZm)).sub (hβm'.mul hZm)
    set E : ℝ := Real.exp (|t| * c) with hEdef
    have hE0 : 0 < E := Real.exp_pos _
    have hβb : ∀ᵐ ω ∂μ, ‖β ω‖ ≤ 2 * E * c⁻¹ := by
      filter_upwards [hZb, h1, h2] with ω hb hneg hpos
      simp only [hβ, Real.norm_eq_abs]
      rcases hc.eq_or_lt with h0 | hcpos
      · subst h0; simp
      · rw [abs_div, abs_of_pos hcpos, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hc)
        have e1 := hE (Zf ω + c) (by rw [abs_of_nonneg hpos]; linarith)
        have e2 := hE (Zf ω) hb
        have p1 := Real.exp_pos (t * (Zf ω + c))
        have p2 := Real.exp_pos (t * Zf ω)
        rw [abs_le]; constructor <;> linarith
    have hαb : ∀ᵐ ω ∂μ, ‖α ω‖ ≤ 3 * E := by
      filter_upwards [hZb, hβb] with ω hb hbb
      simp only [hα, Real.norm_eq_abs]
      have e2 := hE (Zf ω) hb
      have p2 := Real.exp_pos (t * Zf ω)
      have hbb' : |β ω| ≤ 2 * E * c⁻¹ := by simpa using hbb
      have h3 : |β ω * Zf ω| ≤ 2 * E := by
        rw [abs_mul]
        calc |β ω| * |Zf ω| ≤ (2 * E * c⁻¹) * c := mul_le_mul hbb' hb (abs_nonneg _) (by positivity)
          _ ≤ 2 * E := by
              rcases hc.eq_or_lt with h0 | hcpos
              · subst h0; simp; positivity
              · rw [mul_assoc, inv_mul_cancel₀ hcpos.ne', mul_one]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 h3]
    have hαint : Integrable α μ := Integrable.of_bound hαm.aestronglyMeasurable (3 * E) hαb
    have hβVint : Integrable (fun ω => β ω * V ω) μ := hVi.bdd_mul hβm.aestronglyMeasurable hβb
    have hVb : ∀ᵐ ω ∂μ, |V ω| ≤ c := by
      filter_upwards [h1, h2] with ω a b
      have := hlow ω
      have := hup ω
      rw [abs_le]; constructor <;> linarith
    have hexpint : Integrable (fun ω => Real.exp (t * V ω)) μ := by
      refine Integrable.of_bound ?_ E ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hVi.aestronglyMeasurable
      · filter_upwards [hVb] with ω hb
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hE _ hb
    have hsumint : Integrable (fun ω => α ω + β ω * V ω) μ := hαint.add hβVint
    have hpt : ∀ ω, Real.exp (t * V ω) ≤ α ω + β ω * V ω := fun ω => lin (Zf ω) (V ω) t c hc (hlow ω) (hup ω)
    have step1 := condExp_mono (m := m) hexpint hsumint (Filter.Eventually.of_forall hpt)
    have step2 : μ[fun ω => α ω + β ω * V ω | m] =ᵐ[μ] fun ω => α ω := by
      have e1 := condExp_add (m := m) hαint hβVint
      have e2 : μ[α | m] = α := condExp_of_stronglyMeasurable hm hαm'.stronglyMeasurable hαint
      have e3 := condExp_mul_of_stronglyMeasurable_left (m := m) hβm'.stronglyMeasurable (g := V) hβVint hVi
      filter_upwards [e1, e3, hcond] with ω a b hc0
      simp only [Pi.add_apply] at a
      rw [e2] at a
      simp only [Pi.mul_apply] at b
      simp only [Pi.zero_apply] at hc0
      show μ[fun ω => α ω + β ω * V ω | m] ω = α ω
      have b' : μ[fun ω => β ω * V ω | m] ω = 0 := by
        rw [show (fun ω => β ω * V ω) = β * V from rfl, b, hc0]; simp
      rw [show (fun ω => α ω + β ω * V ω) = α + (fun ω => β ω * V ω) from rfl, a, b']
      simp
    have step3 : ∀ᵐ ω ∂μ, α ω ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
      filter_upwards [hZb, h1, h2] with ω hb hneg hpos
      rcases hc.eq_or_lt with h0 | hcpos
      · subst h0
        have : Zf ω = 0 := by rw [abs_le] at hb; linarith [hb.1, hb.2]
        simp [hα, hβ, this]
      · have hp0 : 0 ≤ -Zf ω / c := div_nonneg (by linarith) hc
        have hp1 : -Zf ω / c ≤ 1 := by rw [div_le_one hcpos]; linarith
        have := twopt (-Zf ω / c) c t hp0 hp1 hc
        refine le_trans (le_of_eq ?_) this
        simp only [hα, hβ]
        have e1 : -(-Zf ω / c) * c = Zf ω := by field_simp
        have e2 : (1 - -Zf ω / c) * c = Zf ω + c := by field_simp; ring
        rw [e1, e2]
        field_simp
        ring
    exact (step1.trans step2.le).trans (step3.mono fun ω h => h)
  have tail : ∀ (G : ℕ → MeasurableSpace Ω) (V Z : ℕ → Ω → ℝ) (c : ℕ → ℝ) (n : ℕ),
      (∀ i, G i ≤ mΩ) →
      (∀ i < n, Integrable (V i) μ) → (∀ i < n, Measurable[G i] (Z i)) → (∀ i < n, 0 ≤ c i) →
      (∀ i < n, μ[V i | G i] =ᵐ[μ] 0) → (∀ i < n, ∀ ω, Z i ω ≤ V i ω) →
      (∀ i < n, ∀ ω, V i ω ≤ Z i ω + c i) → (∀ i < n, ∀ j < i, Measurable[G i] (V j)) →
      ∀ ε : ℝ, 0 < ε → μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, V i ω}
        ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ Finset.range n, c i ^ 2) := by
    intro G V Z c n hG hVi hZm hc hcond hlow hup hpast ε hε
    letI : MeasurableSpace Ω := mΩ
    have hVb : ∀ i < n, ∀ᵐ ω ∂μ, |V i ω| ≤ c i := fun i hi =>
      (core (G i) (hG i) (V i) (Z i) (c i) (hVi i hi) (hZm i hi) (hc i hi) (hcond i hi) (hlow i hi) (hup i hi)).1
    have hSb : ∀ k ≤ n, ∀ᵐ ω ∂μ, |∑ i ∈ Finset.range k, V i ω| ≤ ∑ i ∈ Finset.range k, c i := by
      intro k hk
      have : ∀ᵐ ω ∂μ, ∀ i, i < k → |V i ω| ≤ c i := by
        rw [ae_all_iff]; intro i
        by_cases hik : i < k
        · filter_upwards [hVb i (lt_of_lt_of_le hik hk)] with ω h _
          exact h
        · exact Filter.Eventually.of_forall (fun ω h => absurd h hik)
      filter_upwards [this] with ω h
      calc |∑ i ∈ Finset.range k, V i ω| ≤ ∑ i ∈ Finset.range k, |V i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range k, c i := Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.1 hi))
    have hint : ∀ k ≤ n, ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) μ := by
      intro k hk lam
      refine Integrable.of_bound (C := Real.exp (|lam| * ∑ i ∈ Finset.range k, c i)) ?_ ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum _ (fun i hi => (hVi i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)).aestronglyMeasurable))
      · filter_upwards [hSb k hk] with ω h
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        calc lam * ∑ i ∈ Finset.range k, V i ω ≤ |lam * ∑ i ∈ Finset.range k, V i ω| := le_abs_self _
          _ = |lam| * |∑ i ∈ Finset.range k, V i ω| := abs_mul _ _
          _ ≤ |lam| * ∑ i ∈ Finset.range k, c i := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have hmgf : ∀ k ≤ n, ∀ lam : ℝ, ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) ∂μ
        ≤ Real.exp (lam ^ 2 * (∑ i ∈ Finset.range k, c i ^ 2) / 8) := by
      intro k
      induction k with
      | zero => intro _ lam; simp
      | succ k ih =>
        intro hk lam
        have hkn : k < n := hk
        have ihk := ih hkn.le lam
        have hSm : Measurable[G k] (fun ω => ∑ i ∈ Finset.range k, V i ω) := by
          have := Finset.measurable_sum (Finset.range k) (fun i hi => hpast k hkn i (Finset.mem_range.1 hi))
          convert this using 1
        have hgm : StronglyMeasurable[G k] (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) :=
          (Real.continuous_exp.measurable.comp (measurable_const.mul hSm)).stronglyMeasurable
        haveI : IsFiniteMeasure (μ.trim (hG k)) := isFiniteMeasure_trim (hG k)
        have hh : Integrable (fun ω => Real.exp (lam * V k ω)) μ := by
          refine Integrable.of_bound (C := Real.exp (|lam| * c k)) ?_ ?_
          · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
              (hVi k hkn).aestronglyMeasurable
          · filter_upwards [hVb k hkn] with ω h
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            apply Real.exp_le_exp.2
            calc lam * V k ω ≤ |lam * V k ω| := le_abs_self _
              _ = |lam| * |V k ω| := abs_mul _ _
              _ ≤ |lam| * c k := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        have hg : Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) μ := hint k hkn.le lam
        have hgh : Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) * Real.exp (lam * V k ω)) μ := by
          have := hint (k + 1) hk lam
          refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Finset.sum_range_succ, mul_add, Real.exp_add]
        have hcexp := (core (G k) (hG k) (V k) (Z k) (c k) (hVi k hkn) (hZm k hkn) (hc k hkn) (hcond k hkn)
          (hlow k hkn) (hup k hkn)).2 lam
        set g : Ω → ℝ := fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) with hgdef
        set h : Ω → ℝ := fun ω => Real.exp (lam * V k ω) with hhdef
        have e1 : ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range (k + 1), V i ω) ∂μ = ∫ ω, g ω * h ω ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [hgdef, hhdef, Finset.sum_range_succ, mul_add, Real.exp_add]
        have e2 := integral_condExp (μ := μ) (m := G k) (hG k) (f := g * h)
        have e3 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := G k) hgm (g := h) hgh hh
        set K : ℝ := Real.exp (lam ^ 2 * c k ^ 2 / 8) with hK
        have hcint : Integrable (μ[g * h | G k]) μ := integrable_condExp
        have hrhs : Integrable (g * μ[h | G k]) μ := hcint.congr e3
        have hKint : Integrable (fun ω => g ω * K) μ := hg.mul_const K
        have hle : (g * μ[h | G k]) ≤ᵐ[μ] fun ω => g ω * K := by
          filter_upwards [hcexp] with ω hω
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
        calc ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range (k + 1), V i ω) ∂μ
            = ∫ ω, g ω * h ω ∂μ := e1
          _ = ∫ ω, (μ[g * h | G k]) ω ∂μ := by rw [e2]; rfl
          _ = ∫ ω, (g * μ[h | G k]) ω ∂μ := integral_congr_ae e3
          _ ≤ ∫ ω, g ω * K ∂μ := integral_mono_ae hrhs hKint hle
          _ = (∫ ω, g ω ∂μ) * K := integral_mul_const _ _
          _ ≤ Real.exp (lam ^ 2 * (∑ i ∈ Finset.range k, c i ^ 2) / 8) * K :=
              mul_le_mul_of_nonneg_right ihk (Real.exp_pos _).le
          _ = Real.exp (lam ^ 2 * (∑ i ∈ Finset.range (k + 1), c i ^ 2) / 8) := by
              rw [hK, ← Real.exp_add, Finset.sum_range_succ]
              congr 1
              ring
    have hCnn : 0 ≤ ∑ i ∈ Finset.range n, c i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rcases hCnn.eq_or_lt with h0 | hCpos
    · rw [← h0]
      simp only [div_zero, Real.exp_zero]
      exact measureReal_le_one
    · set C : ℝ := ∑ i ∈ Finset.range n, c i ^ 2 with hCdef
      set lam : ℝ := 4 * ε / C with hlam
      have hlam0 : 0 ≤ lam := by positivity
      have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i ∈ Finset.range n, V i ω)
        ε hlam0 (hint n le_rfl lam)
      calc μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, V i ω}
          ≤ Real.exp (-lam * ε) * ProbabilityTheory.mgf (fun ω => ∑ i ∈ Finset.range n, V i ω) μ lam := hch
        _ ≤ Real.exp (-lam * ε) * Real.exp (lam ^ 2 * C / 8) :=
            mul_le_mul_of_nonneg_left (by simpa [ProbabilityTheory.mgf, hCdef] using hmgf n le_rfl lam) (Real.exp_pos _).le
        _ = Real.exp (-2 * ε ^ 2 / C) := by
            rw [← Real.exp_add]
            congr 1
            rw [hlam]
            field_simp
            ring
  intro ε hε m
  let G : ℕ → MeasurableSpace Ω := fun i => if i = 0 then ⊥ else ℱ (i - 1)
  have hG : ∀ i, G i ≤ mΩ := by
    intro i
    simp only [G]
    split_ifs
    · exact bot_le
    · exact ℱ.le _
  obtain ⟨z0, hz0⟩ := hZ_zero
  have hG0 : G 0 = ⊥ := by simp [G]
  have hGs : ∀ j, G (j + 1) = ℱ j := by intro j; simp [G]
  have hZm : ∀ i, Measurable[G i] (Z i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have : Z 0 = fun _ => z0 := funext hz0
      rw [this]
      exact measurable_const
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hGs]
      exact (hZ_pred j).measurable
  have hcond : ∀ i, μ[V i | G i] =ᵐ[μ] 0 := by
    intro i
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [hG0, condExp_bot]
      filter_upwards with ω
      simpa using hV_zero
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hGs]
      exact hV_mds j
  have hpast : ∀ i, ∀ j < i, Measurable[G i] (V j) := by
    intro i j hji
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    rw [hGs]
    exact (hV_adapted j).measurable.mono (ℱ.mono (by omega)) le_rfl
  constructor
  · exact tail G V Z c m hG (fun i _ => hV_int i) (fun i _ => hZm i) (fun i _ => hc i)
      (fun i _ => hcond i) (fun i _ => hlow i) (fun i _ => hup i) (fun i _ j hj => hpast i j hj) ε hε
  · have h := tail G (fun i ω => -V i ω) (fun i ω => -Z i ω - c i) c m hG (fun i _ => (hV_int i).neg)
      (fun i _ => (hZm i).neg.sub_const (c i)) (fun i _ => hc i)
      (fun i _ => by
        have := condExp_neg (μ := μ) (V i) (G i)
        filter_upwards [this, hcond i] with ω a b
        simp only [Pi.neg_apply, Pi.zero_apply] at a b ⊢
        rw [show (fun ω => -V i ω) = -V i from rfl, a, b]; simp)
      (fun i _ ω => by linarith [hup i ω]) (fun i _ ω => by linarith [hlow i ω])
      (fun i _ j hj => (hpast i j hj).neg) ε hε
    have e : {ω | ∑ i ∈ Finset.range m, V i ω ≤ -ε} = {ω | ε ≤ ∑ i ∈ Finset.range m, -V i ω} := by
      ext ω
      simp only [Set.mem_setOf_eq, Finset.sum_neg_distrib]
      constructor <;> intro h <;> linarith
    rw [e]
    exact h


end MohriFoML.OnlineToBatch

