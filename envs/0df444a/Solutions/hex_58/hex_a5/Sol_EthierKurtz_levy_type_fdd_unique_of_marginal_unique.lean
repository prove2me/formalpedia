-- Prove2me | solution 1 for EthierKurtz.levy_type_fdd_unique_of_marginal_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:07:41.425286+00:00
-- url     : https://prove2.me/submissions/5d0b11c9-67df-462a-aa13-15ee06e48c09

import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace U1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- each time-slice is measurable -/
lemma meas_slice {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → E}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (t : ℝ≥0) : Measurable (X t) :=
  hX.comp (measurable_const.prodMk measurable_id)

lemma meas_hist {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → E}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → BoundedContinuousFunction E ℝ) :
    Measurable (fun w => ∏ i, h i (X (r i) w)) :=
  Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (meas_slice hX (r i))

lemma bdd_hist {Ω : Type*} {X : ℝ≥0 → Ω → E} {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → BoundedContinuousFunction E ℝ) :
    ∃ C, ∀ w, ‖∏ i, h i (X (r i) w)‖ ≤ C :=
  ⟨∏ i, ‖h i‖, fun w => by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => (h i).norm_coe_le_norm _⟩

lemma integrable_hist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → E}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → BoundedContinuousFunction E ℝ) :
    Integrable (fun w => ∏ i, h i (X (r i) w)) P := by
  obtain ⟨C, hC⟩ := bdd_hist (X := X) r h
  exact Integrable.of_bound (meas_hist hX r h).aestronglyMeasurable C (ae_of_all _ hC)

/-- The tilted measure. -/
noncomputable def tilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℝ) : Measure Ω :=
  (ENNReal.ofReal (∫ w, H w ∂P))⁻¹ • P.withDensity (fun w => ENNReal.ofReal (H w))

lemma integral_tilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℝ)
    (hH : Measurable H) (hpos : ∀ w, 0 ≤ H w) (hZ : 0 < ∫ w, H w ∂P) (F : Ω → ℝ) :
    ∫ w, F w ∂(tilt P H) = (∫ w, H w ∂P)⁻¹ * ∫ w, H w * F w ∂P := by
  unfold tilt
  rw [integral_smul_measure]
  have h1 : (fun w => ENNReal.ofReal (H w)) = fun w => ((Real.toNNReal (H w) : ℝ≥0) : ENNReal) := by
    rfl
  rw [h1, integral_withDensity_eq_integral_smul (hH.real_toNNReal)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hpos w)]

lemma isProb_tilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : Ω → ℝ) (hH : Measurable H) (hpos : ∀ w, 0 ≤ H w) (hint : Integrable H P)
    (hZ : 0 < ∫ w, H w ∂P) : IsProbabilityMeasure (tilt P H) := by
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos), smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hZ) ENNReal.ofReal_ne_top


lemma levy_shift (a : ℝ≥0 × E → E →L[ℝ] E) (b : ℝ≥0 × E → E) (ν : ℝ≥0 × E → Measure E)
    (s : ℝ≥0) (f : E → ℝ) (u : ℝ≥0) (x : E) :
    EthierKurtz.levyTypeOperator (fun z => a (z.1 + s, z.2)) (fun z => b (z.1 + s, z.2))
      (fun z => ν (z.1 + s, z.2)) f u x = EthierKurtz.levyTypeOperator a b ν f (u + s) x := rfl

lemma time_integral_shift {Ω : Type*} (a : ℝ≥0 × E → E →L[ℝ] E) (b : ℝ≥0 × E → E)
    (ν : ℝ≥0 × E → Measure E) (X : ℝ≥0 → Ω → E) (s s' t' : ℝ≥0) (f : E → ℝ) (w : Ω) :
    ∫ u in (s' : ℝ)..(t' : ℝ), EthierKurtz.levyTypeOperator (fun z => a (z.1 + s, z.2))
        (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) f u.toNNReal
        (X (s + u.toNNReal) w) =
      ∫ u in ((s + s' : ℝ≥0) : ℝ)..((s + t' : ℝ≥0) : ℝ),
        EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X u.toNNReal w) := by
  have := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X u.toNNReal w))
    (a := (s' : ℝ)) (b := (t' : ℝ)) (s : ℝ)
  rw [NNReal.coe_add, NNReal.coe_add, add_comm (s : ℝ), add_comm (s : ℝ), ← this]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hx0 : 0 ≤ x := by
    rcases Set.mem_uIcc.1 hx with h | h
    · exact le_trans s'.2 h.1
    · exact le_trans t'.2 h.1
  have : (x + (s : ℝ)).toNNReal = x.toNNReal + s := by
    apply NNReal.eq
    simp [Real.coe_toNNReal _ hx0]
    positivity
  simp only [this, levy_shift, add_comm s]


theorem solves_tilt {Ω : Type*} [MeasurableSpace Ω]
    {a : ℝ≥0 × E → E →L[ℝ] E} {b : ℝ≥0 × E → E} {ν : ℝ≥0 × E → Measure E}
    {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → E}
    (hX : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {n : ℕ} (r : Fin n → ℝ≥0) (h : Fin n → BoundedContinuousFunction E ℝ)
    (hh : ∀ i x, 0 ≤ h i x) (s : ℝ≥0) (hr : ∀ i, r i ≤ s)
    (hZ : 0 < ∫ w, (∏ i, h i (X (r i) w)) ∂P) :
    EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
      (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2))
      (Measure.map (X s) (tilt P (fun w => ∏ i, h i (X (r i) w))))
      (tilt P (fun w => ∏ i, h i (X (r i) w))) (fun t => X (s + t)) := by
  obtain ⟨hmeas, -, hmg⟩ := hX
  have hHm := meas_hist hmeas r h
  have hHpos : ∀ w, 0 ≤ ∏ i, h i (X (r i) w) := fun w =>
    Finset.prod_nonneg fun i _ => hh i _
  refine ⟨?_, by simp, ?_⟩
  · exact hmeas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  intro f hf hfc s' t' hst n' r' hr' h'
  rw [integral_tilt P _ hHm hHpos hZ]
  have key := hmg f hf hfc (s + s') (s + t') (by gcongr) (n + n')
    (Fin.append r (fun i => s + r' i)) (by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]; exact le_trans (hr j) le_self_add
      · simp only [Fin.append_right]; exact add_le_add_right (hr' j) s)
    (Fin.append h h')
  rw [mul_eq_zero]
  right
  rw [← key]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [time_integral_shift, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring


lemma prod_update_mul {n : ℕ} (h' : Fin n → BoundedContinuousFunction E ℝ) (j0 : Fin n)
    (g : BoundedContinuousFunction E ℝ) (x : Fin n → E) :
    ∏ j, (Function.update h' j0 (h' j0 * g)) j (x j) = (∏ j, h' j (x j)) * g (x j0) := by
  have : ∀ j, (Function.update h' j0 (h' j0 * g)) j (x j) =
      h' j (x j) * (if j = j0 then g (x j0) else 1) := by
    intro j
    by_cases hj : j = j0
    · subst hj; simp
    · simp [Function.update_of_ne hj, hj]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- integral of hist against the initial-law at a history time -/
lemma integral_eq_of_measure_eq_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → E} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : ℝ≥0)
    (g : BoundedContinuousFunction E ℝ) :
    ∫ x, g x ∂(Measure.map (X s) P) = ∫ w, g (X s w) ∂P :=
  integral_map (meas_slice hX s).aemeasurable g.continuous.aestronglyMeasurable


lemma integrable_hist_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → E}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → BoundedContinuousFunction E ℝ) (g : BoundedContinuousFunction E ℝ) (s : ℝ≥0) :
    Integrable (fun w => (∏ i, h i (X (r i) w)) * g (X s w)) P :=
  (integrable_hist hX r h).mul_bdd
    (g.continuous.measurable.comp (meas_slice hX s)).aestronglyMeasurable
    (ae_of_all _ fun w => g.norm_coe_le_norm _)

theorem claim (a : ℝ≥0 × E → E →L[ℝ] E) (b : ℝ≥0 × E → E) (ν : ℝ≥0 × E → Measure E)
    (hmarg : ∀ (s : ℝ≥0) (μ' : Measure E),
      IsProbabilityMeasure μ' →
      ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
        letI : MeasurableSpace Ω₁ := m₁
        ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
          ∀ X₁ : ℝ≥0 → Ω₁ → E,
            EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
              (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₁ X₁ →
            ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
              letI : MeasurableSpace Ω₂ := m₂
              ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                ∀ X₂ : ℝ≥0 → Ω₂ → E,
                  EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
                    (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₂ X₂ →
                  ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (X₁ : ℝ≥0 → Ω₁ → E)
    (hX₁ : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁)
    (Ω₂ : Type) [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X₂ : ℝ≥0 → Ω₂ → E)
    (hX₂ : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂) :
    ∀ (n : ℕ) (t : Fin n → ℝ≥0) (h : Fin n → BoundedContinuousFunction E ℝ),
      (∀ i x, 0 ≤ h i x) →
      ∫ w, (∏ i, h i (X₁ (t i) w)) ∂P₁ = ∫ w, (∏ i, h i (X₂ (t i) w)) ∂P₂ := by
  intro n
  induction n with
  | zero => intro t h _; simp
  | succ n ih =>
    intro t h hh
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    set r : Fin n → ℝ≥0 := fun j => t (k.succAbove j) with hr_def
    set h' : Fin n → BoundedContinuousFunction E ℝ := fun j => h (k.succAbove j) with hh'_def
    have hh' : ∀ j x, 0 ≤ h' j x := fun j x => hh _ x
    set s : ℝ≥0 := Finset.univ.sup r with hs_def
    have hr : ∀ j, r j ≤ s := fun j => Finset.le_sup (Finset.mem_univ j)
    have hsk : s ≤ t k := Finset.sup_le fun j _ => hk _ (Finset.mem_univ _)
    set τ := t k - s
    have htk : t k = s + τ := (add_tsub_cancel_of_le hsk).symm
    have hsplit : ∀ {Ω : Type} (X : ℝ≥0 → Ω → E) (w : Ω),
        ∏ i, h i (X (t i) w) = (∏ j, h' j (X (r j) w)) * h k (X (s + τ) w) := by
      intro Ω X w; rw [Fin.prod_univ_succAbove _ k, ← htk, mul_comm]
    simp_rw [hsplit]
    -- the history integrals agree, also after multiplying by a function of X_s
    have aux : ∀ g : BoundedContinuousFunction E ℝ, (∀ x, 0 ≤ g x) →
        ∫ w, (∏ j, h' j (X₁ (r j) w)) * g (X₁ s w) ∂P₁ =
          ∫ w, (∏ j, h' j (X₂ (r j) w)) * g (X₂ s w) ∂P₂ := by
      intro g hg
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have hs0 : s = 0 := by simp [hs_def]
        simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hs0]
        rw [← integral_eq_of_measure_eq_aux hX₁.1, hX₁.2.1,
          ← integral_eq_of_measure_eq_aux hX₂.1, hX₂.2.1]
      · obtain ⟨j0, -, hj0⟩ :=
          Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r
        have key := ih r (Function.update h' j0 (h' j0 * g)) (by
          intro j x
          by_cases hj : j = j0
          · subst hj; simp only [Function.update_self, BoundedContinuousFunction.coe_mul,
              Pi.mul_apply]; exact mul_nonneg (hh' _ _) (hg _)
          · rw [Function.update_of_ne hj]; exact hh' _ _)
        rw [← hs_def] at hj0
        simp only [prod_update_mul h' j0 g (fun j => X₁ (r j) _),
          prod_update_mul h' j0 g (fun j => X₂ (r j) _)] at key
        rw [hj0]
        exact key
    have hZ : ∫ w, (∏ j, h' j (X₁ (r j) w)) ∂P₁ = ∫ w, (∏ j, h' j (X₂ (r j) w)) ∂P₂ :=
      ih r h' hh'
    have hpos₁ : ∀ w, 0 ≤ ∏ j, h' j (X₁ (r j) w) := fun w =>
      Finset.prod_nonneg fun j _ => hh' j _
    have hpos₂ : ∀ w, 0 ≤ ∏ j, h' j (X₂ (r j) w) := fun w =>
      Finset.prod_nonneg fun j _ => hh' j _
    have hZ0 : 0 ≤ ∫ w, (∏ j, h' j (X₁ (r j) w)) ∂P₁ := integral_nonneg hpos₁
    rcases hZ0.lt_or_eq with hZpos | hZzero
    · have hZpos₂ : 0 < ∫ w, (∏ j, h' j (X₂ (r j) w)) ∂P₂ := hZ ▸ hZpos
      have := isProb_tilt P₁ _ (meas_hist hX₁.1 r h') hpos₁ (integrable_hist hX₁.1 r h') hZpos
      have := isProb_tilt P₂ _ (meas_hist hX₂.1 r h') hpos₂ (integrable_hist hX₂.1 r h') hZpos₂
      have sol₁ := solves_tilt hX₁ r h' hh' s hr hZpos
      have sol₂ := solves_tilt hX₂ r h' hh' s hr hZpos₂
      set T₁ := tilt P₁ (fun w => ∏ j, h' j (X₁ (r j) w))
      set T₂ := tilt P₂ (fun w => ∏ j, h' j (X₂ (r j) w))
      -- initial laws of the tilted shifted processes agree
      have tilt_int : ∀ (g : BoundedContinuousFunction E ℝ) (τ' : ℝ≥0),
          (∫ x, g x ∂(Measure.map (X₁ (s + τ')) T₁) =
            (∫ w, (∏ j, h' j (X₁ (r j) w)) ∂P₁)⁻¹ *
              ∫ w, (∏ j, h' j (X₁ (r j) w)) * g (X₁ (s + τ') w) ∂P₁) ∧
          (∫ x, g x ∂(Measure.map (X₂ (s + τ')) T₂) =
            (∫ w, (∏ j, h' j (X₂ (r j) w)) ∂P₂)⁻¹ *
              ∫ w, (∏ j, h' j (X₂ (r j) w)) * g (X₂ (s + τ') w) ∂P₂) := by
        intro g τ'
        constructor
        · rw [integral_eq_of_measure_eq_aux hX₁.1, integral_tilt P₁ _
            (meas_hist hX₁.1 r h') hpos₁ hZpos]
        · rw [integral_eq_of_measure_eq_aux hX₂.1, integral_tilt P₂ _
            (meas_hist hX₂.1 r h') hpos₂ hZpos₂]
      have init : Measure.map (X₁ s) T₁ = Measure.map (X₂ s) T₂ := by
        have : IsProbabilityMeasure (Measure.map (X₁ s) T₁) :=
          Measure.isProbabilityMeasure_map (meas_slice hX₁.1 s).aemeasurable
        have : IsProbabilityMeasure (Measure.map (X₂ s) T₂) :=
          Measure.isProbabilityMeasure_map (meas_slice hX₂.1 s).aemeasurable
        apply ext_of_forall_integral_eq_of_IsFiniteMeasure
        intro g
        have e1 := (tilt_int g 0).1
        have e2 := (tilt_int g 0).2
        simp only [add_zero] at e1 e2
        rw [e1, e2, hZ]
        congr 1
        set gp : BoundedContinuousFunction E ℝ := g + BoundedContinuousFunction.const E ‖g‖
        have hgp : ∀ x, 0 ≤ gp x := fun x => by
          have h1 : gp x = g x + ‖g‖ := rfl
          have h2 := g.norm_coe_le_norm x
          rw [Real.norm_eq_abs] at h2
          rw [h1]; linarith [neg_abs_le (g x)]
        have hsplit2 : ∀ {Ω : Type} (X : ℝ≥0 → Ω → E) (w : Ω),
            (∏ j, h' j (X (r j) w)) * g (X s w) =
              (∏ j, h' j (X (r j) w)) * gp (X s w) - ‖g‖ * ∏ j, h' j (X (r j) w) := by
          intro Ω X w
          have h1 : gp (X s w) = g (X s w) + ‖g‖ := rfl
          rw [h1]; ring
        simp_rw [hsplit2]
        rw [integral_sub (integrable_hist_mul hX₁.1 r h' gp s)
            ((integrable_hist hX₁.1 r h').const_mul _),
          integral_sub (integrable_hist_mul hX₂.1 r h' gp s)
            ((integrable_hist hX₂.1 r h').const_mul _),
          integral_const_mul, integral_const_mul, aux gp hgp, hZ]
      have hμ' : IsProbabilityMeasure (Measure.map (X₁ s) T₁) :=
        Measure.isProbabilityMeasure_map (meas_slice hX₁.1 s).aemeasurable
      rw [← init] at sol₂
      have hm := hmarg s _ hμ' Ω₁ _ T₁ inferInstance _ sol₁ Ω₂ _ T₂ inferInstance _ sol₂ τ
      have f1 := (tilt_int (h k) τ).1
      have f2 := (tilt_int (h k) τ).2
      rw [hm, f2, ← hZ] at f1
      have hZne : (∫ w, (∏ j, h' j (X₁ (r j) w)) ∂P₁) ≠ 0 := hZpos.ne'
      rw [← hZ] at f2
      have := congrArg (fun z => (∫ w, (∏ j, h' j (X₁ (r j) w)) ∂P₁) * z) f1
      simp only [← mul_assoc, mul_inv_cancel₀ hZne, one_mul] at this
      exact this.symm
    · -- the history weight vanishes a.e.
      have z₁ := (integral_eq_zero_iff_of_nonneg hpos₁ (integrable_hist hX₁.1 r h')).1
        hZzero.symm
      have z₂ := (integral_eq_zero_iff_of_nonneg hpos₂ (integrable_hist hX₂.1 r h')).1
        (hZ ▸ hZzero.symm)
      rw [integral_eq_zero_of_ae (by filter_upwards [z₁] with w hw; simp [hw]),
        integral_eq_zero_of_ae (by filter_upwards [z₂] with w hw; simp [hw])]


lemma ext_pi_nonneg {n : ℕ} {m1 m2 : Measure (Fin n → E)} [IsFiniteMeasure m1]
    [IsFiniteMeasure m2]
    (h : ∀ f : Fin n → BoundedContinuousFunction E ℝ, (∀ i x, 0 ≤ f i x) →
      ∫ x, (∏ i, f i (x i)) ∂m1 = ∫ x, (∏ i, f i (x i)) ∂m2) : m1 = m2 := by
  let e : (Fin n → E) → (Fin n → E) × (Fin 0 → E) := fun x => (x, Fin.elim0)
  have he : Measurable e := measurable_id.prodMk measurable_const
  have key : m1.map e = m2.map e := by
    apply Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction
    intro f g
    rw [lintegral_map (by fun_prop) he, lintegral_map (by fun_prop) he]
    simp only [e, Finset.univ_eq_empty, Finset.prod_empty]
    let F : Fin n → BoundedContinuousFunction E ℝ := fun i =>
      ⟨⟨fun x => ((f i x : ℝ≥0) : ℝ), NNReal.continuous_coe.comp (f i).continuous⟩,
        (f i).map_bounded'⟩
    have hF := h F (fun i x => (f i x).2)
    have hint : ∀ m : Measure (Fin n → E), IsFiniteMeasure m →
        Integrable (fun x : Fin n → E => ∏ i, F i (x i)) m := by
      intro m _
      refine Integrable.of_bound (C := ∏ i, ‖F i‖)
        (continuous_finsetProd _ fun i _ => (F i).continuous.comp (continuous_apply i)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => (F i).norm_coe_le_norm _
    have hconv : ∀ m : Measure (Fin n → E), IsFiniteMeasure m →
        ∫⁻ x, ((∏ i, f i (x i) : ℝ≥0) : ℝ≥0∞) ∂m = ENNReal.ofReal (∫ x, ∏ i, F i (x i) ∂m) := by
      intro m hm
      rw [ofReal_integral_eq_lintegral_ofReal (hint m hm)
        (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (f i (x i)).2)]
      refine lintegral_congr fun x => ?_
      have hFi : ∀ i y, F i y = ((f i y : ℝ≥0) : ℝ) := fun _ _ => rfl
      simp only [hFi]
      rw [← NNReal.coe_prod, ENNReal.ofReal_coe_nnreal, ENNReal.ofNNReal_finsetProd]
    have := congrArg ENNReal.ofReal hF
    rw [← hconv m1 inferInstance, ← hconv m2 inferInstance] at this
    simpa using this
  have : m1 = (m1.map e).map Prod.fst := by
    rw [Measure.map_map measurable_fst he]; simp [e, Function.comp_def]
  rw [this, key, Measure.map_map measurable_fst he]; simp [e, Function.comp_def]

end U1

open U1 in
theorem solution (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (hmarg : ∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ' →
      ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
        letI : MeasurableSpace Ω₁ := m₁
        ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
          ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
            EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
              (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₁ X₁ →
            ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
              letI : MeasurableSpace Ω₂ := m₂
              ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                  EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
                    (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₂ X₂ →
                  ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d))
    (hX₁ : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁)
    (Ω₂ : Type) [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d))
    (hX₂ : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂)
    (n : ℕ) (t : Fin n → ℝ≥0) :
    Measure.map (fun w i => X₁ (t i) w) P₁ = Measure.map (fun w i => X₂ (t i) w) P₂ := by
  have hm₁ : Measurable (fun w i => X₁ (t i) w) :=
    measurable_pi_lambda _ fun i => meas_slice hX₁.1 (t i)
  have hm₂ : Measurable (fun w i => X₂ (t i) w) :=
    measurable_pi_lambda _ fun i => meas_slice hX₂.1 (t i)
  haveI := Measure.isProbabilityMeasure_map (μ := P₁) hm₁.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := P₂) hm₂.aemeasurable
  apply ext_pi_nonneg
  intro f hf
  have hc : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) => ∏ i, f i (x i)) :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  rw [integral_map hm₁.aemeasurable hc.aestronglyMeasurable,
    integral_map hm₂.aemeasurable hc.aestronglyMeasurable]
  exact claim a b ν hmarg μ Ω₁ P₁ X₁ hX₁ Ω₂ P₂ X₂ hX₂ n t f hf
