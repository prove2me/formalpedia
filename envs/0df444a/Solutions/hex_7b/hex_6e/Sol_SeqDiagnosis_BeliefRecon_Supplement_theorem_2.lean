-- Prove2me | solution 1 for SeqDiagnosis.BeliefRecon.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:48.598957+00:00
-- url     : https://prove2.me/submissions/e53db8a4-b3d3-4993-912f-ef72ee26dce7

import Mathlib
import Definitions.hex_c9.hex_4b.Def_SeqDiagnosis_BeliefRecon_Supplement_Value

open SeqDiagnosis
open SeqDiagnosis.BeliefRecon
open SeqDiagnosis.BeliefRecon.Supplement

/-- Theorem 2 (ω-convexity of the stopping regions), both parts, finite horizon `T`. -/
theorem solution {Y : Type*} [MeasurableSpace Y] {N p r : ℕ}
    (M : Model Y N p) (hS : M.Standing) (hETM : M.ETM)
    (R : Matrix (Fin N) (Fin r) ℝ) (P : Matrix (Fin r) (Fin p) ℝ)
    (hRP : M.Bmat = R * P) (hR : R.rank = r) (hP : P.rank = r)
    (θ : Fin (N + 1) → ℝ) (hθ : θ ∈ stdSimplex ℝ (Fin (N + 1)))
    (C : Costs N) (hC : C.Standing) (T : ℕ) :
    (∀ i : Fin (N + 1), (∀ j, j ≠ i → C.a i i < C.a i j) →
      ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ xa ∈ OmegaStop M C R P θ T t i,
        omegaVertex M R P t i xa ⊆ OmegaStop M C R P θ T t i) ∧
    (∀ (i : Fin (N + 1)) (t : ℕ), 1 ≤ t →
      ∀ xa ∈ OmegaStop M C R P θ T t i, ∀ xb ∈ OmegaStop M C R P θ T t i,
        ∀ s : ℕ, t ≤ s → s ≤ T →
          omegaCurve M R P θ s t xa xb ⊆ OmegaStop M C R P θ T s i) := by
            have hvert : ∀ i : Fin (N + 1), (∀ j, j ≠ i → C.a i i < C.a i j) →
                ∀ t : ℕ, t ≤ T → (Pi.single i 1 : Fin (N + 1) → ℝ) ∈ Gamma M C T t i := by
              clear hRP hR hP hθ
              intro i hi t _
              obtain ⟨_, hpos, hint0, hintg⟩ := hS
              have hstop : ∀ j, stopValue C j (Pi.single i 1 : Fin (N + 1) → ℝ) = C.a i j := by
                intro j
                simp [stopValue, Pi.single_apply]
              have hterm : termValue C (Pi.single i 1 : Fin (N + 1) → ℝ) = C.a i i := by
                unfold termValue
                apply le_antisymm
                · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (hstop i).le
                · apply Finset.le_inf'
                  intro j _
                  rw [hstop j]
                  by_cases hj : j = i
                  · rw [hj]
                  · exact (hi j hj).le
              have hfpos : ∀ y, 0 < M.f i y := by
                intro y
                induction i using Fin.cases with
                | zero => exact hpos y
                | succ k =>
                  rw [hETM k y]
                  exact mul_pos (hpos y) (Real.exp_pos _)
              have hfint : ∫ y, M.f i y ∂M.μ = 1 := by
                clear hfpos hterm hstop hi
                induction i using Fin.cases with
                | zero => exact hint0
                | succ k =>
                  have hμ : M.μ ≠ 0 := by
                    intro h
                    rw [h] at hint0
                    simp at hint0
                  have hI : 0 < ∫ y, Real.exp (dotProduct (M.beta k) (M.h y)) * M.f 0 y ∂M.μ := by
                    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
                      (fun y => (mul_pos (Real.exp_pos _) (hpos y)).le) (hintg k)]
                    have hs : Function.support
                        (fun y => Real.exp (dotProduct (M.beta k) (M.h y)) * M.f 0 y) = Set.univ := by
                      ext y
                      simpa using ((hpos y).ne')
                    rw [hs]
                    exact (MeasureTheory.Measure.measure_univ_pos).2 hμ
                  have he : ∀ y, M.f k.succ y = Real.exp (M.normConst (M.beta k)) *
                      (Real.exp (dotProduct (M.beta k) (M.h y)) * M.f 0 y) := by
                    intro y
                    rw [hETM k y, Real.exp_add]
                    ring
                  simp_rw [he]
                  rw [MeasureTheory.integral_const_mul]
                  unfold Model.normConst
                  rw [Real.exp_neg, Real.exp_log hI]
                  exact inv_mul_cancel₀ hI.ne'
              have hsum : ∀ y, ∑ l, (Pi.single i 1 : Fin (N + 1) → ℝ) l * M.f l y = M.f i y := by
                intro y
                simp [Pi.single_apply]
              have hbayes : ∀ y, bayes M.f (Pi.single i 1 : Fin (N + 1) → ℝ) y = Pi.single i 1 := by
                intro y
                funext j
                unfold bayes
                rw [hsum y]
                by_cases hj : j = i
                · subst hj
                  simp [(hfpos y).ne']
                · simp [hj]
              have hval : ∀ k, valueToGo M C k (Pi.single i 1 : Fin (N + 1) → ℝ) = C.a i i := by
                intro k
                induction k with
                | zero => exact hterm
                | succ k ih =>
                  have hw : waitValue M C (valueToGo M C k) (Pi.single i 1 : Fin (N + 1) → ℝ)
                      = C.c i + C.a i i := by
                    unfold waitValue
                    simp_rw [hbayes, hsum, ih]
                    rw [MeasureTheory.integral_const_mul, hfint, mul_one]
                    simp [Pi.single_apply]
                  show min _ _ = _
                  rw [hterm, hw]
                  exact min_eq_left (by linarith [hC.2 i])
              refine ⟨single_mem_stdSimplex ℝ i, ?_⟩
              unfold value
              rw [hval, hstop]
            have hconv : ∀ (i : Fin (N + 1)) (t : ℕ), t ≤ T → Convex ℝ (Gamma M C T t i) := by
              clear hvert hRP hR hP hθ
              classical
              obtain ⟨hmeas, hf0, hint1, hexp⟩ := hS
              obtain ⟨ha, hc⟩ := hC
              have fpos : ∀ i y, 0 < M.f i y := by
                intro i y
                refine Fin.cases (hf0 y) (fun k => ?_) i
                rw [hETM k y]
                exact mul_pos (hf0 y) (Real.exp_pos _)
              have fint : ∀ i, MeasureTheory.Integrable (M.f i) M.μ := by
                intro i
                refine Fin.cases ?_ (fun k => ?_) i
                · by_contra hcon
                  rw [MeasureTheory.integral_undef hcon] at hint1
                  exact zero_ne_one hint1
                · have h1 := (hexp k).const_mul (Real.exp (M.normConst (M.beta k)))
                  refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
                  simp only []
                  rw [hETM k y, Real.exp_add]
                  ring
              -- s-finiteness of the observation measure
              have hsf : MeasureTheory.SFinite M.μ := by
                have hm0 : Measurable (fun y => ENNReal.ofReal (M.f 0 y)) := (hmeas 0).ennreal_ofReal
                have : MeasureTheory.IsFiniteMeasure
                    (M.μ.withDensity (fun y => ENNReal.ofReal (M.f 0 y))) :=
                  MeasureTheory.isFiniteMeasure_withDensity_ofReal (fint 0).2
                have hback : (M.μ.withDensity (fun y => ENNReal.ofReal (M.f 0 y))).withDensity
                    (fun y => (ENNReal.ofReal (M.f 0 y))⁻¹) = M.μ := by
                  apply MeasureTheory.withDensity_inv_same hm0
                  · exact Filter.Eventually.of_forall fun y =>
                      (ENNReal.ofReal_pos.mpr (hf0 y)).ne'
                  · exact Filter.Eventually.of_forall fun y => ENNReal.ofReal_ne_top
                rw [← hback]
                infer_instance
              set S : Set (Fin (N + 1) → ℝ) := stdSimplex ℝ (Fin (N + 1)) with hSdef
              have hSconv : Convex ℝ S := convex_stdSimplex ℝ _
              have spos : ∀ q ∈ S, ∀ y, 0 < ∑ i, q i * M.f i y := by
                intro q hq y
                have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ q i * M.f i y :=
                  fun i _ => mul_nonneg (hq.1 i) (fpos i y).le
                refine lt_of_le_of_ne (Finset.sum_nonneg hnn) (fun h0 => ?_)
                have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0.symm
                have hq0 : ∀ i, q i = 0 := fun i =>
                  (mul_eq_zero.1 (hz i (Finset.mem_univ i))).resolve_right (fpos i y).ne'
                have := hq.2
                simp [hq0] at this
              have bmem : ∀ q ∈ S, ∀ y, bayes M.f q y ∈ S := by
                intro q hq y
                refine ⟨fun j => div_nonneg (mul_nonneg (hq.1 j) (fpos j y).le) (spos q hq y).le, ?_⟩
                simp only [bayes]
                rw [← Finset.sum_div, div_self (spos q hq y).ne']
              have slin : ∀ (q1 q2 : Fin (N + 1) → ℝ) (a b : ℝ) (g : Fin (N + 1) → ℝ),
                  ∑ i, (a • q1 + b • q2) i * g i = a * ∑ i, q1 i * g i + b * ∑ i, q2 i * g i := by
                intro q1 q2 a b g
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
              have term_le : ∀ j q, termValue C q ≤ stopValue C j q := fun j q =>
                Finset.inf'_le _ (Finset.mem_univ j)
              have term_nonneg : ∀ q ∈ S, 0 ≤ termValue C q := by
                intro q hq
                refine Finset.le_inf' _ _ fun j _ => ?_
                exact Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (ha i j)
              have term_bdd : ∀ q ∈ S, termValue C q ≤ ∑ i, C.a i 0 := by
                intro q hq
                refine (term_le 0 q).trans (Finset.sum_le_sum fun i _ => ?_)
                have hle : q i ≤ 1 := by
                  rw [← hq.2]
                  exact Finset.single_le_sum (fun k _ => hq.1 k) (Finset.mem_univ i)
                exact mul_le_of_le_one_left (ha i 0) hle
              have term_conc : ConcaveOn ℝ S (termValue C) := by
                refine ⟨hSconv, ?_⟩
                intro q1 hq1 q2 hq2 a b ha' hb' hab
                refine Finset.le_inf' _ _ fun j _ => ?_
                have h : stopValue C j (a • q1 + b • q2) = a * stopValue C j q1 + b * stopValue C j q2 :=
                  slin q1 q2 a b (fun i => C.a i j)
                rw [h, smul_eq_mul, smul_eq_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left (term_le j q1) ha')
                  (mul_le_mul_of_nonneg_left (term_le j q2) hb')
              have term_meas : Measurable (termValue C) := by
                have hcont : Continuous (termValue C) := by
                  unfold termValue
                  refine Continuous.finset_inf'_apply _ fun j _ => ?_
                  unfold stopValue
                  fun_prop
                exact hcont.measurable
              have bayes_meas : Measurable
                  (fun z : (Fin (N + 1) → ℝ) × Y => bayes M.f z.1 z.2) := by
                refine measurable_pi_lambda _ fun j => ?_
                simp only [bayes]
                have h1 : ∀ i, Measurable (fun z : (Fin (N + 1) → ℝ) × Y => z.1 i * M.f i z.2) := fun i =>
                  ((measurable_pi_apply i).comp measurable_fst).mul ((hmeas i).comp measurable_snd)
                exact (h1 j).div (Finset.measurable_sum _ fun i _ => h1 i)
              have s_meas : Measurable
                  (fun z : (Fin (N + 1) → ℝ) × Y => ∑ i, z.1 i * M.f i z.2) := by
                refine Finset.measurable_sum _ fun i _ => ?_
                exact ((measurable_pi_apply i).comp measurable_fst).mul ((hmeas i).comp measurable_snd)
              have key : ∀ k : ℕ, Measurable (valueToGo M C k) ∧ (∀ q ∈ S, 0 ≤ valueToGo M C k q) ∧
                  (∀ q ∈ S, valueToGo M C k q ≤ termValue C q) ∧ ConcaveOn ℝ S (valueToGo M C k) := by
                intro k
                induction k with
                | zero => exact ⟨term_meas, term_nonneg, fun q _ => le_rfl, term_conc⟩
                | succ k ih =>
                  obtain ⟨hWm, hW0, hWt, hWc⟩ := ih
                  set W := valueToGo M C k with hWdef
                  have hjoint : Measurable (fun z : (Fin (N + 1) → ℝ) × Y =>
                      W (bayes M.f z.1 z.2) * ∑ i, z.1 i * M.f i z.2) :=
                    (hWm.comp bayes_meas).mul s_meas
                  have hwm : Measurable (waitValue M C W) := by
                    unfold waitValue
                    refine Measurable.add ?_ ?_
                    · exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _
                    · exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
                        (ν := M.μ) hjoint.stronglyMeasurable).measurable
                  have hi : ∀ q ∈ S, MeasureTheory.Integrable
                      (fun y => W (bayes M.f q y) * ∑ i, q i * M.f i y) M.μ := by
                    intro q hq
                    have hsI : MeasureTheory.Integrable (fun y => ∑ i, q i * M.f i y) M.μ :=
                      MeasureTheory.integrable_finsetSum _ fun i _ => (fint i).const_mul (q i)
                    refine (hsI.const_mul (∑ i, C.a i 0)).mono'
                      (hjoint.comp measurable_prodMk_left).aestronglyMeasurable
                      (Filter.Eventually.of_forall fun y => ?_)
                    have hb := bmem q hq y
                    have hs := (spos q hq y).le
                    rw [Real.norm_of_nonneg (mul_nonneg (hW0 _ hb) hs)]
                    exact mul_le_mul_of_nonneg_right ((hWt _ hb).trans (term_bdd _ hb)) hs
                  have hw0 : ∀ q ∈ S, 0 ≤ waitValue M C W q := by
                    intro q hq
                    refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (hc i)) ?_
                    exact MeasureTheory.integral_nonneg fun y =>
                      mul_nonneg (hW0 _ (bmem q hq y)) (spos q hq y).le
                  have hwc : ConcaveOn ℝ S (waitValue M C W) := by
                    refine ⟨hSconv, ?_⟩
                    intro q1 hq1 q2 hq2 a b ha' hb' hab
                    have hq := hSconv hq1 hq2 ha' hb' hab
                    simp only [smul_eq_mul]
                    unfold waitValue
                    rw [slin q1 q2 a b C.c]
                    have hI : a * (∫ y, W (bayes M.f q1 y) * (∑ i, q1 i * M.f i y) ∂M.μ) +
                        b * (∫ y, W (bayes M.f q2 y) * (∑ i, q2 i * M.f i y) ∂M.μ) ≤
                        ∫ y, W (bayes M.f (a • q1 + b • q2) y) *
                          (∑ i, (a • q1 + b • q2) i * M.f i y) ∂M.μ := by
                      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
                        ← MeasureTheory.integral_add ((hi q1 hq1).const_mul a) ((hi q2 hq2).const_mul b)]
                      refine MeasureTheory.integral_mono
                        (((hi q1 hq1).const_mul a).add ((hi q2 hq2).const_mul b)) (hi _ hq) fun y => ?_
                      have hs1 := spos q1 hq1 y
                      have hs2 := spos q2 hq2 y
                      have hs := spos _ hq y
                      have hsl := slin q1 q2 a b (fun i => M.f i y)
                      try beta_reduce at hsl
                      try beta_reduce
                      generalize hgs : ∑ i, (a • q1 + b • q2) i * M.f i y = s at *
                      generalize hgs1 : ∑ i, q1 i * M.f i y = s1 at *
                      generalize hgs2 : ∑ i, q2 i * M.f i y = s2 at *
                      have hbay : bayes M.f (a • q1 + b • q2) y =
                          (a * s1 / s) • bayes M.f q1 y + (b * s2 / s) • bayes M.f q2 y := by
                        funext j
                        simp only [bayes, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgs
                        rw [hgs, hgs1, hgs2]
                        field_simp
                      have hconc := hWc.2 (bmem q1 hq1 y) (bmem q2 hq2 y)
                        (show 0 ≤ a * s1 / s by positivity) (show 0 ≤ b * s2 / s by positivity)
                        (by rw [← add_div, ← hsl, div_self hs.ne'])
                      rw [hbay]
                      simp only [smul_eq_mul] at hconc
                      have h3 := mul_le_mul_of_nonneg_right hconc hs.le
                      refine le_trans (le_of_eq ?_) h3
                      field_simp
                    linarith [hI]
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · show Measurable (fun q => min (termValue C q) (waitValue M C W q))
                    exact term_meas.min hwm
                  · intro q hq
                    exact le_min (term_nonneg q hq) (hw0 q hq)
                  · intro q _
                    exact min_le_left _ _
                  · exact term_conc.inf hwc
              intro i t _ q1 hq1 q2 hq2 a b ha' hb' hab
              obtain ⟨_, _, hVt, hVc⟩ := key (T - t)
              obtain ⟨hs1, hv1⟩ := hq1
              obtain ⟨hs2, hv2⟩ := hq2
              have hq := hSconv hs1 hs2 ha' hb' hab
              refine ⟨hq, le_antisymm ((hVt _ hq).trans (term_le i _)) ?_⟩
              have h : stopValue C i (a • q1 + b • q2) = a * stopValue C i q1 + b * stopValue C i q2 :=
                slin q1 q2 a b (fun k => C.a k i)
              rw [h, ← hv1, ← hv2]
              exact hVc.2 hs1 hs2 ha' hb' hab
            have hmonoV : (∀ t : ℕ, t < T → ∀ q ∈ stdSimplex ℝ (Fin (N + 1)),
                value M C T t q ≤ value M C T (t + 1) q) ∧
                (∀ (i : Fin (N + 1)) (t : ℕ), t + 1 ≤ T → Gamma M C T t i ⊆ Gamma M C T (t + 1) i) := by
              clear hvert hconv hRP hR hP hθ
              classical
              obtain ⟨hfm, hf0, hint0, hexp⟩ := hS
              obtain ⟨ha, hc⟩ := hC
              have hfpos : ∀ i y, 0 < M.f i y := by
                intro i y
                refine Fin.cases (hf0 y) (fun j => ?_) i
                rw [hETM j y]
                exact mul_pos (hf0 y) (Real.exp_pos _)
              have hfi0 : MeasureTheory.Integrable (M.f 0) M.μ := by
                by_contra hcon
                rw [MeasureTheory.integral_undef hcon] at hint0
                exact zero_ne_one hint0
              have hfi : ∀ i, MeasureTheory.Integrable (M.f i) M.μ := by
                intro i
                refine Fin.cases hfi0 (fun j => ?_) i
                have h1 : M.f j.succ = fun y => Real.exp (M.normConst (M.beta j)) *
                    (Real.exp (M.beta j ⬝ᵥ M.h y) * M.f 0 y) := by
                  funext y
                  rw [hETM j y, Real.exp_add]
                  ring
                rw [h1]
                exact (hexp j).const_mul _
              have hsf : MeasureTheory.SFinite M.μ := by
                have hmeas : Measurable (fun y => ENNReal.ofReal (M.f 0 y)) := (hfm 0).ennreal_ofReal
                have hfin : MeasureTheory.IsFiniteMeasure
                    (M.μ.withDensity (fun y => ENNReal.ofReal (M.f 0 y))) :=
                  MeasureTheory.isFiniteMeasure_withDensity_ofReal hfi0.2
                have h2 : (M.μ.withDensity (fun y => ENNReal.ofReal (M.f 0 y))).withDensity
                    (fun y => ENNReal.ofReal (M.f 0 y))⁻¹ = M.μ := by
                  apply MeasureTheory.withDensity_inv_same hmeas
                  · exact Filter.Eventually.of_forall (fun y => by
                      simpa using hf0 y)
                  · exact Filter.Eventually.of_forall (fun y => ENNReal.ofReal_ne_top)
                rw [← h2]
                infer_instance
              have hden : ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), ∀ y, 0 < ∑ i, q i * M.f i y := by
                intro q hq y
                have hnn : ∀ i ∈ Finset.univ, 0 ≤ q i * M.f i y :=
                  fun i _ => mul_nonneg (hq.1 i) (hfpos i y).le
                refine lt_of_le_of_ne (Finset.sum_nonneg hnn) (fun h0 => ?_)
                have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0.symm
                have : ∑ i, q i = 0 := Finset.sum_eq_zero (fun i hi => by
                  rcases mul_eq_zero.1 (hz i hi) with h | h
                  · exact h
                  · exact absurd h (hfpos i y).ne')
                rw [hq.2] at this
                exact one_ne_zero this
              have hbayes : ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), ∀ y,
                  bayes M.f q y ∈ stdSimplex ℝ (Fin (N + 1)) := by
                intro q hq y
                refine ⟨fun j => div_nonneg (mul_nonneg (hq.1 j) (hfpos j y).le) (hden q hq y).le, ?_⟩
                simp only [bayes]
                rw [← Finset.sum_div, div_self (hden q hq y).ne']
              have hstopm : ∀ j, Measurable (stopValue C j) := by
                intro j
                unfold stopValue
                fun_prop
              have htermm : Measurable (termValue C) := by
                have : termValue C = Finset.univ.inf' Finset.univ_nonempty (fun j => stopValue C j) := by
                  funext q
                  simp [termValue, Finset.inf'_apply]
                rw [this]
                exact Finset.inf'_induction (p := fun g : (Fin (N + 1) → ℝ) → ℝ => Measurable g) _ _
                  (fun g1 h1 g2 h2 => h1.inf h2) (fun j _ => hstopm j)
              have hjm : ∀ W : (Fin (N + 1) → ℝ) → ℝ, Measurable W →
                  Measurable (fun z : (Fin (N + 1) → ℝ) × Y =>
                    W (bayes M.f z.1 z.2) * (∑ i, z.1 i * M.f i z.2)) := by
                intro W hW
                have hs : Measurable (fun z : (Fin (N + 1) → ℝ) × Y => ∑ i, z.1 i * M.f i z.2) := by
                  refine Finset.measurable_sum _ (fun i _ => ?_)
                  exact ((measurable_pi_apply i).comp measurable_fst).mul ((hfm i).comp measurable_snd)
                refine (hW.comp ?_).mul hs
                refine measurable_pi_lambda _ (fun j => ?_)
                exact (((measurable_pi_apply j).comp measurable_fst).mul
                  ((hfm j).comp measurable_snd)).div hs
              have hVm : ∀ k, Measurable (valueToGo M C k) := by
                intro k
                induction k with
                | zero => exact htermm
                | succ k ih =>
                  have hI : Measurable (fun q : Fin (N + 1) → ℝ =>
                      ∫ y, valueToGo M C k (bayes M.f q y) * (∑ i, q i * M.f i y) ∂M.μ) :=
                    ((hjm _ ih).stronglyMeasurable.integral_prod_right').measurable
                  have hcm : Measurable (fun q : Fin (N + 1) → ℝ => ∑ i, q i * C.c i) := by fun_prop
                  exact htermm.min (hcm.add hI)
              have hterm0 : ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), 0 ≤ termValue C q := by
                intro q hq
                refine Finset.le_inf' _ _ (fun j _ => ?_)
                exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq.1 i) (ha i j))
              have hV0 : ∀ k, ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), 0 ≤ valueToGo M C k q := by
                intro k
                induction k with
                | zero => exact hterm0
                | succ k ih =>
                  intro q hq
                  refine le_min (hterm0 q hq) (add_nonneg ?_ ?_)
                  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq.1 i) (hc i))
                  · exact MeasureTheory.integral_nonneg (fun y =>
                      mul_nonneg (ih _ (hbayes q hq y)) (hden q hq y).le)
              have hVterm : ∀ k q, valueToGo M C k q ≤ termValue C q := by
                intro k q
                cases k with
                | zero => exact le_rfl
                | succ k => exact min_le_left _ _
              have htermA : ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), termValue C q ≤ ∑ i, C.a i 0 := by
                intro q hq
                refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (N + 1)))).trans ?_
                refine Finset.sum_le_sum (fun i _ => ?_)
                have h1 : q i ≤ 1 := by
                  rw [← hq.2]
                  exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
                exact mul_le_of_le_one_left (ha i 0) h1
              have hVint : ∀ k, ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), MeasureTheory.Integrable
                  (fun y => valueToGo M C k (bayes M.f q y) * (∑ i, q i * M.f i y)) M.μ := by
                intro k q hq
                have hqF : MeasureTheory.Integrable (fun y => ∑ i, q i * M.f i y) M.μ :=
                  MeasureTheory.integrable_finsetSum _ (fun i _ => (hfi i).const_mul _)
                refine (hqF.const_mul (∑ i, C.a i 0)).mono' ?_ ?_
                · exact ((hjm _ (hVm k)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                · refine Filter.Eventually.of_forall (fun y => ?_)
                  have hb := hbayes q hq y
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 k _ hb) (hden q hq y).le)]
                  exact mul_le_mul_of_nonneg_right ((hVterm k _).trans (htermA _ hb)) (hden q hq y).le
              have hmono : ∀ k, ∀ q ∈ stdSimplex ℝ (Fin (N + 1)),
                  valueToGo M C (k + 1) q ≤ valueToGo M C k q := by
                intro k
                induction k with
                | zero => exact fun q _ => hVterm 1 q
                | succ k ih =>
                  intro q hq
                  refine min_le_min le_rfl (add_le_add le_rfl ?_)
                  refine MeasureTheory.integral_mono (hVint (k + 1) q hq) (hVint k q hq) (fun y => ?_)
                  exact mul_le_mul_of_nonneg_right (ih _ (hbayes q hq y)) (hden q hq y).le
              have hmain : ∀ t : ℕ, t < T → ∀ q ∈ stdSimplex ℝ (Fin (N + 1)),
                  value M C T t q ≤ value M C T (t + 1) q := by
                intro t ht q hq
                have h1 : T - t = (T - (t + 1)) + 1 := by omega
                unfold value
                rw [h1]
                exact hmono _ q hq
              refine ⟨hmain, ?_⟩
              rintro i t ht q ⟨hq, hv⟩
              refine ⟨hq, le_antisymm ?_ ?_⟩
              · exact (hVterm _ q).trans (Finset.inf'_le _ (Finset.mem_univ i))
              · rw [← hv]
                exact hmain t (by omega) q hq
            have hDpos : ∀ w : Fin N → ℝ, (∀ k, 0 ≤ w k) → (∀ k, θ k.succ ≠ 0 → 0 < w k) →
                0 < θ 0 + ∑ k, w k := by
              intro w hw hw'
              rcases (hθ.1 0).lt_or_eq with h0 | h0
              · exact add_pos_of_pos_of_nonneg h0 (Finset.sum_nonneg fun k _ => hw k)
              · have hs := hθ.2
                rw [Fin.sum_univ_succ, ← h0, zero_add] at hs
                have hex : ∃ k : Fin N, θ k.succ ≠ 0 := by
                  by_contra hcon
                  push_neg at hcon
                  simp [hcon] at hs
                obtain ⟨k, hk⟩ := hex
                rw [← h0, zero_add]
                exact Finset.sum_pos' (fun k _ => hw k) ⟨k, Finset.mem_univ k, hw' k hk⟩
            have hD : ∀ (t : ℕ) (x : Fin r → ℝ), 0 < θ 0 +
                ∑ k : Fin N, θ k.succ * Real.exp ((t : ℝ) * (betaZero M R P k + (R.mulVec x) k)) := by
              intro t x
              refine hDpos _ (fun k => mul_nonneg (hθ.1 _) (Real.exp_pos _).le) (fun k hk => ?_)
              exact mul_pos (lt_of_le_of_ne (hθ.1 _) (Ne.symm hk)) (Real.exp_pos _)
            have hT0 : ∀ (t : ℕ) (x : Fin r → ℝ), Tcal M R P t x θ 0 = θ 0 / (θ 0 +
                ∑ k : Fin N, θ k.succ * Real.exp ((t : ℝ) * (betaZero M R P k + (R.mulVec x) k))) := by
              intro t x
              have h := hD t x
              show 1 - ∑ j : Fin N, (θ j.succ * Real.exp ((t : ℝ) * (betaZero M R P j + (R.mulVec x) j))) /
                (θ 0 + ∑ k : Fin N, θ k.succ * Real.exp ((t : ℝ) * (betaZero M R P k + (R.mulVec x) k))) = _
              rw [← Finset.sum_div, eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne']
              ring
            have hTs : ∀ (t : ℕ) (x : Fin r → ℝ) (j : Fin N), Tcal M R P t x θ j.succ =
                (θ j.succ * Real.exp ((t : ℝ) * (betaZero M R P j + (R.mulVec x) j))) / (θ 0 +
                ∑ k : Fin N, θ k.succ * Real.exp ((t : ℝ) * (betaZero M R P k + (R.mulVec x) k))) :=
              fun t x j => rfl
            have hTmem : ∀ (t : ℕ) (x : Fin r → ℝ),
                Tcal M R P t x θ ∈ stdSimplex ℝ (Fin (N + 1)) := by
              intro t x
              have h := hD t x
              refine ⟨fun i => ?_, ?_⟩
              · refine Fin.cases ?_ (fun k => ?_) i
                · rw [hT0]
                  exact div_nonneg (hθ.1 0) h.le
                · rw [hTs]
                  exact div_nonneg (mul_nonneg (hθ.1 _) (Real.exp_pos _).le) h.le
              · rw [Fin.sum_univ_succ, hT0]
                simp_rw [hTs]
                rw [← Finset.sum_div, ← add_div, div_self h.ne']
            have hchain : ∀ (i : Fin (N + 1)) (t s : ℕ), t ≤ s → s ≤ T →
                Gamma M C T t i ⊆ Gamma M C T s i := by
              intro i t s hts
              induction s, hts using Nat.le_induction with
              | base => exact fun _ => subset_rfl
              | succ s hs ih => exact fun h => (ih (by omega)).trans (hmonoV.2 i s h)
            refine ⟨?_, ?_⟩
            · rintro i hi t _ htT xa ⟨_, hxa⟩ x ⟨hx, hzero, hposi⟩
              refine ⟨hx, ?_⟩
              have hA : Tcal M R P t xa θ ∈ Gamma M C T t i := ⟨hTmem t xa, hxa⟩
              have hv := hvert i hi t htT
              revert hzero hposi hA hv
              refine Fin.cases ?_ (fun k => ?_) i
              · intro _ h
                exact absurd h (lt_irrefl _)
              · intro hzero hposi hA hv
                have hsame : ∀ j : Fin N, j ≠ k → (R.mulVec x) j = (R.mulVec xa) j := by
                  intro j hj
                  have h : (R.mulVec (x - xa)) j = 0 :=
                    hzero j.succ (fun h => hj (Fin.succ_injective _ h))
                  rw [Matrix.mulVec_sub, Pi.sub_apply] at h
                  linarith
                have hbig : (R.mulVec xa) k < (R.mulVec x) k := by
                  have h : 0 < (R.mulVec (x - xa)) k := hposi
                  rw [Matrix.mulVec_sub, Pi.sub_apply] at h
                  linarith
                set w : Fin N → ℝ := fun j =>
                  θ j.succ * Real.exp ((t : ℝ) * (betaZero M R P j + (R.mulVec xa) j)) with hw
                set w' : Fin N → ℝ := fun j =>
                  θ j.succ * Real.exp ((t : ℝ) * (betaZero M R P j + (R.mulVec x) j)) with hw'
                have hww : ∀ j, j ≠ k → w' j = w j := by
                  intro j hj
                  simp only [hw, hw', hsame j hj]
                have hwk : w k ≤ w' k := by
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hθ.1 _)
                  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg t)
                have hd1 : 0 < θ 0 + ∑ j, w j := hD t xa
                have hd2 : 0 < θ 0 + ∑ j, w' j := hD t x
                have hdd : (θ 0 + ∑ j, w' j) - (θ 0 + ∑ j, w j) = w' k - w k := by
                  have : ∑ j, w' j - ∑ j, w j = w' k - w k := by
                    rw [← Finset.sum_sub_distrib]
                    exact Finset.sum_eq_single k (fun j _ hj => by rw [hww j hj, sub_self])
                      (fun h => absurd (Finset.mem_univ k) h)
                  linarith
                have e0 : Tcal M R P t xa θ 0 = θ 0 / (θ 0 + ∑ j, w j) := hT0 t xa
                have e0' : Tcal M R P t x θ 0 = θ 0 / (θ 0 + ∑ j, w' j) := hT0 t x
                have es : ∀ j : Fin N, Tcal M R P t xa θ j.succ = w j / (θ 0 + ∑ j, w j) := hTs t xa
                have es' : ∀ j : Fin N, Tcal M R P t x θ j.succ = w' j / (θ 0 + ∑ j, w' j) := hTs t x
                generalize hgD : θ 0 + ∑ j, w j = D at *
                generalize hgD' : θ 0 + ∑ j, w' j = D' at *
                have hcomb : Tcal M R P t x θ = (D / D') • Tcal M R P t xa θ +
                    (1 - D / D') • (Pi.single k.succ 1 : Fin (N + 1) → ℝ) := by
                  funext l
                  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
                  refine Fin.cases ?_ (fun j => ?_) l
                  · rw [e0, e0', Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm]
                    field_simp
                    try ring
                  · rw [es, es']
                    by_cases hj : j = k
                    · subst hj
                      rw [Pi.single_eq_same]
                      field_simp
                      linarith
                    · rw [Pi.single_eq_of_ne (fun h => hj (Fin.succ_injective _ h)), hww j hj]
                      field_simp
                      try ring
                have hle : D / D' ≤ 1 := (div_le_one hd2).2 (by linarith)
                have hmem := hconv k.succ t htT hA hv (div_pos hd1 hd2).le (sub_nonneg.2 hle)
                  (by ring)
                rw [← hcomb] at hmem
                exact hmem.2
            · rintro i t _ xa ⟨_, hxa⟩ xb ⟨_, hxb⟩ s hts hsT x ⟨hx, ρ, hρ, hcomb⟩
              refine ⟨hx, ?_⟩
              have hmem := hconv i t (hts.trans hsT) (show Tcal M R P t xa θ ∈ _ from ⟨hTmem t xa, hxa⟩)
                (show Tcal M R P t xb θ ∈ _ from ⟨hTmem t xb, hxb⟩) hρ.1.le (sub_nonneg.2 hρ.2.le)
                (by ring)
              rw [← hcomb] at hmem
              exact (hchain i t s hts hsT hmem).2
