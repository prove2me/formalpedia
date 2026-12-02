-- Prove2me | solution 1 for BollobasChromatic.Main.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:29:40.271554+00:00
-- url     : https://prove2.me/submissions/dc43d211-f0dc-46de-ae09-a871f4590d01

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace BollobasChromatic.Main

open MeasureTheory

theorem _root_.solution {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Martingale X ℱ P)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = ∫ ω', X 0 ω' ∂P)
    (c : ℝ) (hc : 0 < c) (hbd : ∀ k, ∀ᵐ ω ∂P, |X (k + 1) ω - X k ω| ≤ c)
    (m : ℕ) (a : ℝ) (ha : 0 < a) :
    let b : ℝ := (m : ℝ) * c ^ 2
    P.real {ω | X m ω ≤ (∫ ω', X m ω' ∂P) - a} ≤ (b / (a + b)) ^ (a + b) * Real.exp a ∧
      (b / (a + b)) ^ (a + b) * Real.exp a ≤ Real.exp (-(a ^ 2 / (2 * (a + b))))  := by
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
      Integrable V P → Measurable[m] Zf → 0 ≤ c → P[V | m] =ᵐ[P] 0 → (∀ᵐ ω ∂P, Zf ω ≤ V ω) →
      (∀ᵐ ω ∂P, V ω ≤ Zf ω + c) →
      (∀ᵐ ω ∂P, |V ω| ≤ c) ∧ ∀ t : ℝ, P[fun ω => Real.exp (t * V ω) | m] ≤ᵐ[P] fun _ => Real.exp (t ^ 2 * c ^ 2 / 8) := by
    intro m hm V Zf c hVi hZm hc hcond hlow hup
    letI : MeasurableSpace Ω := mΩ
    haveI : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
    have hZm' : Measurable Zf := hZm.mono hm le_rfl
    have hZi : Integrable Zf P := by
      refine ((hVi.abs).add (integrable_const c)).mono' hZm'.aestronglyMeasurable ?_
      filter_upwards [hlow, hup] with ω h1 h2
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (V ω), neg_abs_le (V ω), le_abs_self (V ω)]
    have hW : Integrable (fun ω => Zf ω + c) P := hZi.add (integrable_const c)
    have hZc : P[Zf | m] = Zf := condExp_of_stronglyMeasurable hm hZm.stronglyMeasurable hZi
    have hWc : P[fun ω => Zf ω + c | m] = fun ω => Zf ω + c :=
      condExp_of_stronglyMeasurable hm (hZm.stronglyMeasurable.add stronglyMeasurable_const) hW
    have h1 : ∀ᵐ ω ∂P, Zf ω ≤ 0 := by
      have := condExp_mono (m := m) hZi hVi hlow
      filter_upwards [this, hcond] with ω h1 h2
      rw [hZc] at h1
      simpa [h2] using h1
    have h2 : ∀ᵐ ω ∂P, 0 ≤ Zf ω + c := by
      have := condExp_mono (m := m) hVi hW hup
      filter_upwards [this, hcond] with ω h1 h2
      rw [hWc] at h1
      simpa [h2] using h1
    have hVb0 : ∀ᵐ ω ∂P, |V ω| ≤ c := by
      filter_upwards [h1, h2, hlow, hup] with ω a b a1 b1
      rw [abs_le]; constructor <;> linarith
    refine ⟨hVb0, fun t => ?_⟩
    set β : Ω → ℝ := fun ω => (Real.exp (t * (Zf ω + c)) - Real.exp (t * Zf ω)) / c with hβ
    set α : Ω → ℝ := fun ω => Real.exp (t * Zf ω) - β ω * Zf ω with hα
    have hZb : ∀ᵐ ω ∂P, |Zf ω| ≤ c := by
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
    have hβb : ∀ᵐ ω ∂P, ‖β ω‖ ≤ 2 * E * c⁻¹ := by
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
    have hαb : ∀ᵐ ω ∂P, ‖α ω‖ ≤ 3 * E := by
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
    have hαint : Integrable α P := Integrable.of_bound hαm.aestronglyMeasurable (3 * E) hαb
    have hβVint : Integrable (fun ω => β ω * V ω) P := hVi.bdd_mul hβm.aestronglyMeasurable hβb
    have hVb : ∀ᵐ ω ∂P, |V ω| ≤ c := hVb0
    have hexpint : Integrable (fun ω => Real.exp (t * V ω)) P := by
      refine Integrable.of_bound ?_ E ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hVi.aestronglyMeasurable
      · filter_upwards [hVb] with ω hb
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hE _ hb
    have hsumint : Integrable (fun ω => α ω + β ω * V ω) P := hαint.add hβVint
    have hpt : ∀ᵐ ω ∂P, Real.exp (t * V ω) ≤ α ω + β ω * V ω := by
      filter_upwards [hlow, hup] with ω a b
      exact lin (Zf ω) (V ω) t c hc a b
    have step1 := condExp_mono (m := m) hexpint hsumint hpt
    have step2 : P[fun ω => α ω + β ω * V ω | m] =ᵐ[P] fun ω => α ω := by
      have e1 := condExp_add (m := m) hαint hβVint
      have e2 : P[α | m] = α := condExp_of_stronglyMeasurable hm hαm'.stronglyMeasurable hαint
      have e3 := condExp_mul_of_stronglyMeasurable_left (m := m) hβm'.stronglyMeasurable (g := V) hβVint hVi
      filter_upwards [e1, e3, hcond] with ω a b hc0
      simp only [Pi.add_apply] at a
      rw [e2] at a
      simp only [Pi.mul_apply] at b
      simp only [Pi.zero_apply] at hc0
      show P[fun ω => α ω + β ω * V ω | m] ω = α ω
      have b' : P[fun ω => β ω * V ω | m] ω = 0 := by
        rw [show (fun ω => β ω * V ω) = β * V from rfl, b, hc0]; simp
      rw [show (fun ω => α ω + β ω * V ω) = α + (fun ω => β ω * V ω) from rfl, a, b']
      simp
    have step3 : ∀ᵐ ω ∂P, α ω ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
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
      (∀ i < n, Integrable (V i) P) → (∀ i < n, Measurable[G i] (Z i)) → (∀ i < n, 0 ≤ c i) →
      (∀ i < n, P[V i | G i] =ᵐ[P] 0) → (∀ i < n, ∀ᵐ ω ∂P, Z i ω ≤ V i ω) →
      (∀ i < n, ∀ᵐ ω ∂P, V i ω ≤ Z i ω + c i) → (∀ i < n, ∀ j < i, Measurable[G i] (V j)) →
      ∀ ε : ℝ, 0 < ε → P.real {ω | ε ≤ ∑ i ∈ Finset.range n, V i ω}
        ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ Finset.range n, c i ^ 2) := by
    intro G V Z c n hG hVi hZm hc hcond hlow hup hpast ε hε
    letI : MeasurableSpace Ω := mΩ
    have hVb : ∀ i < n, ∀ᵐ ω ∂P, |V i ω| ≤ c i := fun i hi =>
      (core (G i) (hG i) (V i) (Z i) (c i) (hVi i hi) (hZm i hi) (hc i hi) (hcond i hi) (hlow i hi) (hup i hi)).1
    have hSb : ∀ k ≤ n, ∀ᵐ ω ∂P, |∑ i ∈ Finset.range k, V i ω| ≤ ∑ i ∈ Finset.range k, c i := by
      intro k hk
      have : ∀ᵐ ω ∂P, ∀ i, i < k → |V i ω| ≤ c i := by
        rw [ae_all_iff]; intro i
        by_cases hik : i < k
        · filter_upwards [hVb i (lt_of_lt_of_le hik hk)] with ω h _
          exact h
        · exact Filter.Eventually.of_forall (fun ω h => absurd h hik)
      filter_upwards [this] with ω h
      calc |∑ i ∈ Finset.range k, V i ω| ≤ ∑ i ∈ Finset.range k, |V i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range k, c i := Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.1 hi))
    have hint : ∀ k ≤ n, ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) P := by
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
    have hmgf : ∀ k ≤ n, ∀ lam : ℝ, ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) ∂P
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
        haveI : IsFiniteMeasure (P.trim (hG k)) := isFiniteMeasure_trim (hG k)
        have hh : Integrable (fun ω => Real.exp (lam * V k ω)) P := by
          refine Integrable.of_bound (C := Real.exp (|lam| * c k)) ?_ ?_
          · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
              (hVi k hkn).aestronglyMeasurable
          · filter_upwards [hVb k hkn] with ω h
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            apply Real.exp_le_exp.2
            calc lam * V k ω ≤ |lam * V k ω| := le_abs_self _
              _ = |lam| * |V k ω| := abs_mul _ _
              _ ≤ |lam| * c k := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        have hg : Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) P := hint k hkn.le lam
        have hgh : Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) * Real.exp (lam * V k ω)) P := by
          have := hint (k + 1) hk lam
          refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Finset.sum_range_succ, mul_add, Real.exp_add]
        have hcexp := (core (G k) (hG k) (V k) (Z k) (c k) (hVi k hkn) (hZm k hkn) (hc k hkn) (hcond k hkn)
          (hlow k hkn) (hup k hkn)).2 lam
        set g : Ω → ℝ := fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) with hgdef
        set h : Ω → ℝ := fun ω => Real.exp (lam * V k ω) with hhdef
        have e1 : ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range (k + 1), V i ω) ∂P = ∫ ω, g ω * h ω ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [hgdef, hhdef, Finset.sum_range_succ, mul_add, Real.exp_add]
        have e2 := integral_condExp (μ := P) (m := G k) (hG k) (f := g * h)
        have e3 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := G k) hgm (g := h) hgh hh
        set K : ℝ := Real.exp (lam ^ 2 * c k ^ 2 / 8) with hK
        have hcint : Integrable (P[g * h | G k]) P := integrable_condExp
        have hrhs : Integrable (g * P[h | G k]) P := hcint.congr e3
        have hKint : Integrable (fun ω => g ω * K) P := hg.mul_const K
        have hle : (g * P[h | G k]) ≤ᵐ[P] fun ω => g ω * K := by
          filter_upwards [hcexp] with ω hω
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
        calc ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range (k + 1), V i ω) ∂P
            = ∫ ω, g ω * h ω ∂P := e1
          _ = ∫ ω, (P[g * h | G k]) ω ∂P := by rw [e2]; rfl
          _ = ∫ ω, (g * P[h | G k]) ω ∂P := integral_congr_ae e3
          _ ≤ ∫ ω, g ω * K ∂P := integral_mono_ae hrhs hKint hle
          _ = (∫ ω, g ω ∂P) * K := integral_mul_const _ _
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
      have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i ∈ Finset.range n, V i ω)
        ε hlam0 (hint n le_rfl lam)
      calc P.real {ω | ε ≤ ∑ i ∈ Finset.range n, V i ω}
          ≤ Real.exp (-lam * ε) * ProbabilityTheory.mgf (fun ω => ∑ i ∈ Finset.range n, V i ω) P lam := hch
        _ ≤ Real.exp (-lam * ε) * Real.exp (lam ^ 2 * C / 8) :=
            mul_le_mul_of_nonneg_left (by simpa [ProbabilityTheory.mgf, hCdef] using hmgf n le_rfl lam) (Real.exp_pos _).le
        _ = Real.exp (-2 * ε ^ 2 / C) := by
            rw [← Real.exp_add]
            congr 1
            rw [hlam]
            field_simp
            ring
  have calcB : ∀ u : ℝ, 0 ≤ u → (1 + u) * Real.log (1 + u) ≤ u + u ^ 2 / 2 := by
    intro u hu
    have hmono : MonotoneOn (fun x : ℝ => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x)) (Set.Ici 0) := by
      have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x))
          (x - Real.log (1 + x)) x := by
        intro x hx
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
        have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
          have := h1.log (by positivity)
          simpa using this
        have h3 := (h1.mul h2)
        have h4 : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + x) x := by
          have := ((hasDerivAt_id' x).add ((hasDerivAt_pow 2 x).div_const 2))
          exact this.congr_deriv (by simp)
        have hx1 : (1 + x) ≠ 0 := by positivity
        exact (h4.sub h3).congr_deriv (by field_simp; ring)
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro x hx
        have hx' : 0 ≤ x := hx
        refine ContinuousAt.continuousWithinAt ?_
        have : ContinuousAt (fun x : ℝ => (1 + x) * Real.log (1 + x)) x :=
          (continuousAt_const.add continuousAt_id).mul
            (Real.continuousAt_log (by positivity) |>.comp (continuousAt_const.add continuousAt_id))
        exact ((continuousAt_id.add ((continuousAt_id.pow 2).div_const 2))).sub this
      · intro x hx
        rw [interior_Ici] at hx
        exact (hderiv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hderiv x hx).deriv]
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by have : (0:ℝ) < x := hx; linarith)
        linarith
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp at this
    linarith
  have calcC : ∀ u : ℝ, 0 ≤ u → 2 * u / (2 + u) ≤ Real.log (1 + u) := by
    intro u hu
    have hmono : MonotoneOn (fun x : ℝ => Real.log (1 + x) - 2 * x / (2 + x)) (Set.Ici 0) := by
      have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => Real.log (1 + x) - 2 * x / (2 + x))
          (1 / (1 + x) - 4 / (2 + x) ^ 2) x := by
        intro x hx
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
        have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
          have := h1.log (by positivity)
          simpa using this
        have h5 : HasDerivAt (fun x : ℝ => 2 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 2
        have h6a : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
          simpa using (hasDerivAt_id' x).const_mul 2
        have h6 := h6a.div h5 (by positivity)
        have hx1 : (1 + x) ≠ 0 := by positivity
        have hx2 : (2 + x) ≠ 0 := by positivity
        exact (h2.sub h6).congr_deriv (by field_simp; ring)
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro x hx
        have hx' : 0 ≤ x := hx
        refine ContinuousAt.continuousWithinAt ?_
        have h7 : ContinuousAt (fun x : ℝ => Real.log (1 + x)) x :=
          (Real.continuousAt_log (by positivity)).comp (continuousAt_const.add continuousAt_id)
        have h8 : ContinuousAt (fun x : ℝ => 2 * x / (2 + x)) x :=
          (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) (by positivity)
        exact h7.sub h8
      · intro x hx
        rw [interior_Ici] at hx
        exact (hderiv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hderiv x hx).deriv]
        have hx' : (0 : ℝ) < x := hx
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg x]
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp at this
    linarith
  intro b
  have hmr : ∀ S T : Set Ω, S ≤ᵐ[P] T → P.real S ≤ P.real T := fun S T h =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  have hint0 : ∫ ω, X m ω ∂P = ∫ ω, X 0 ω ∂P := by
    have h1 := integral_condExp (μ := P) (m := ℱ 0) (ℱ.le 0) (f := X m)
    have h2 := hX.2 0 m (Nat.zero_le m)
    rw [← h1]
    exact integral_congr_ae h2
  by_cases hm0 : m = 0
  · subst hm0
    have hb0 : b = 0 := by simp [b]
    have hS0 : P {ω | X 0 ω ≤ (∫ ω', X 0 ω' ∂P) - a} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hX0] with ω h hS
      have hS' : X 0 ω ≤ (∫ ω', X 0 ω' ∂P) - a := hS
      linarith
    have hS : P.real {ω | X 0 ω ≤ (∫ ω', X 0 ω' ∂P) - a} = 0 := by simp [measureReal_def, hS0]
    have hz : ((0 : ℝ) / (a + 0)) ^ (a + 0) = 0 := by rw [zero_div, add_zero]; exact Real.zero_rpow ha.ne'
    show P.real _ ≤ (b / (a + b)) ^ (a + b) * Real.exp a ∧ _
    rw [hS, hb0, hz, zero_mul]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hbpos : 0 < b := by simp only [b]; positivity
    have hXi : ∀ k, Integrable (X k) P := fun k => hX.integrable k
    have hXs : ∀ k, StronglyMeasurable[ℱ k] (X k) := fun k => hX.1 k
    set V : ℕ → Ω → ℝ := fun k ω => X (k + 1) ω - X k ω with hV
    have hVi : ∀ k, Integrable (V k) P := fun k => (hXi (k + 1)).sub (hXi k)
    have hcond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0 := by
      intro k
      have e1 := condExp_sub (m := ℱ k) (hXi (k + 1)) (hXi k)
      have e2 := hX.2 k (k + 1) (Nat.le_succ k)
      have e3 : P[X k | ℱ k] = X k := condExp_of_stronglyMeasurable (ℱ.le k) (hXs k) (hXi k)
      filter_upwards [e1, e2] with ω h h2
      simp only [Pi.sub_apply, Pi.zero_apply] at h ⊢
      have hVe : V k = X (k + 1) - X k := rfl
      rw [hVe, h, h2, e3]
      simp
    have hlow : ∀ k, ∀ᵐ ω ∂P, -c ≤ V k ω := by
      intro k
      filter_upwards [hbd k] with ω h
      exact (abs_le.1 h).1
    have hup : ∀ k, ∀ᵐ ω ∂P, V k ω ≤ -c + 2 * c := by
      intro k
      filter_upwards [hbd k] with ω h
      have := (abs_le.1 h).2
      linarith
    have hpast : ∀ i, ∀ j < i, Measurable[ℱ i] (V j) := by
      intro i j hj
      have h1 : Measurable[ℱ i] (X (j + 1)) := (hXs (j + 1)).measurable.mono (ℱ.mono (by omega)) le_rfl
      have h2 : Measurable[ℱ i] (X j) := (hXs j).measurable.mono (ℱ.mono (by omega)) le_rfl
      exact h1.sub h2
    have h2 := tail (fun i => ℱ i) (fun i ω => -V i ω) (fun i ω => -(-c) - 2 * c) (fun _ => 2 * c) m
      (fun i => ℱ.le i) (fun i _ => (hVi i).neg) (fun i _ => measurable_const) (fun _ _ => by positivity)
      (fun i _ => by
        have := condExp_neg (μ := P) (V i) (ℱ i)
        filter_upwards [this, hcond i] with ω a b
        simp only [Pi.neg_apply, Pi.zero_apply] at a b ⊢
        rw [show (fun ω => -V i ω) = -V i from rfl, a, b]; simp)
      (fun i _ => by filter_upwards [hup i] with ω h; linarith)
      (fun i _ => by filter_upwards [hlow i] with ω h; linarith)
      (fun i _ j hj => (hpast i j hj).neg) a ha
    have hC : ∑ i ∈ Finset.range m, (2 * c) ^ 2 = 4 * b := by
      simp only [b, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hC] at h2
    have hS : P.real {ω | X m ω ≤ (∫ ω', X m ω' ∂P) - a} ≤ Real.exp (-2 * a ^ 2 / (4 * b)) := by
      refine le_trans (hmr _ _ ?_) h2
      filter_upwards [hX0] with ω h0 hSω
      have hSω' : X m ω ≤ (∫ ω', X m ω' ∂P) - a := hSω
      show a ≤ ∑ i ∈ Finset.range m, -V i ω
      rw [Finset.sum_neg_distrib]
      have hsum : ∑ i ∈ Finset.range m, V i ω = X m ω - X 0 ω := Finset.sum_range_sub (fun k => X k ω) m
      rw [hsum]
      rw [hint0] at hSω'
      linarith
    have hb' : 0 < a + b := by positivity
    set L : ℝ := Real.log (1 + a / b) with hL
    have hlogeq : Real.log (b / (a + b)) = -L := by
      simp only [hL]
      rw [show 1 + a / b = (a + b) / b by rw [add_div, div_self hbpos.ne', add_comm]]
      rw [Real.log_div hb'.ne' hbpos.ne', Real.log_div hbpos.ne' hb'.ne']
      ring
    have hB1 : (b / (a + b)) ^ (a + b) * Real.exp a = Real.exp (a - (a + b) * L) := by
      rw [Real.rpow_def_of_pos (by positivity), hlogeq, ← Real.exp_add]
      congr 1
      ring
    have hBi := calcB (a / b) (by positivity)
    have h1 : (a + b) * L ≤ a + a ^ 2 / (2 * b) := by
      have := mul_le_mul_of_nonneg_left hBi hbpos.le
      have e1 : b * ((1 + a / b) * L) = (a + b) * L := by field_simp; ring
      have e2 : b * (a / b + (a / b) ^ 2 / 2) = a + a ^ 2 / (2 * b) := by field_simp
      rw [← hL] at this
      linarith
    have hCi := calcC (a / b) (by positivity)
    have e3 : 2 * (a / b) / (2 + a / b) = 2 * a / (2 * b + a) := by field_simp
    rw [e3] at hCi
    have h2' : (a + b) * (2 * a / (2 * b + a)) ≤ (a + b) * L := mul_le_mul_of_nonneg_left hCi hb'.le
    have key : a + a ^ 2 / (2 * (a + b)) ≤ (a + b) * (2 * a / (2 * b + a)) := by
      rw [show (a + b) * (2 * a / (2 * b + a)) = 2 * a * (a + b) / (2 * b + a) by ring, ← sub_nonneg]
      have : 2 * a * (a + b) / (2 * b + a) - (a + a ^ 2 / (2 * (a + b))) = a ^ 3 / ((2 * b + a) * (2 * (a + b))) := by
        field_simp
        ring
      rw [this]
      positivity
    show P.real _ ≤ (b / (a + b)) ^ (a + b) * Real.exp a ∧ _
    rw [hB1]
    refine ⟨hS.trans (Real.exp_le_exp.2 ?_), Real.exp_le_exp.2 ?_⟩
    · have : -2 * a ^ 2 / (4 * b) = -(a ^ 2 / (2 * b)) := by field_simp; ring
      rw [this]
      linarith
    · linarith


end BollobasChromatic.Main

