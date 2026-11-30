-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.ate_glauber_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:09:32.783823+00:00
-- url     : https://prove2.me/submissions/9a9d5978-8016-4817-9dd3-255db3545109

import Definitions.hex_64.hex_de.Def_TFIMPhaseDiagram_Classical_entropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.GKL
open TFIMPhaseDiagram.Classical

section Base
variable {n : ℕ} {A : Type} [MeasurableSpace A] (μ : Fin n → Measure A) [hμ : ∀ i, IsProbabilityMeasure (μ i)]
  (V : (Fin n → A) → ℝ)

/-- partition function of the `i`-th conditional law -/
def Zi (x : Fin n → A) (i : Fin n) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)

/-- global partition function -/
def Zg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂(Measure.pi μ)

/-- the Glauber kernel at site `i` -/
def Kr (x : Fin n → A) (i : Fin n) : Measure (Fin n → A) :=
  (conditionalLaw μ V x i).map (fun y => Function.update x i y)

variable {μ V}

lemma exp_bounds (B : ℝ) (hB : ∀ x, |V x| ≤ B) (x : Fin n → A) :
    ENNReal.ofReal (Real.exp (-B)) ≤ ENNReal.ofReal (Real.exp (V x)) ∧
      ENNReal.ofReal (Real.exp (V x)) ≤ ENNReal.ofReal (Real.exp B) := by
  have h := abs_le.mp (hB x)
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.1), ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.2)⟩

lemma Zi_pos (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (x : Fin n → A) (i : Fin n) :
    Zi μ V x i ≠ 0 ∧ Zi μ V x i ≠ ∞ := by
  constructor
  · apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-B)) := by simp [Real.exp_pos]
      _ = ∫⁻ _y, ENNReal.ofReal (Real.exp (-B)) ∂(μ i) := by simp
      _ ≤ Zi μ V x i := lintegral_mono (fun y => (exp_bounds B hB _).1)
  · apply ne_of_lt
    calc Zi μ V x i ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp B) ∂(μ i) := lintegral_mono (fun y => (exp_bounds B hB _).2)
      _ < ∞ := by simp

lemma Zg_pos (B : ℝ) (hB : ∀ x, |V x| ≤ B) : Zg μ V ≠ 0 ∧ Zg μ V ≠ ∞ := by
  constructor
  · apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-B)) := by simp [Real.exp_pos]
      _ = ∫⁻ _x, ENNReal.ofReal (Real.exp (-B)) ∂(Measure.pi μ) := by simp
      _ ≤ Zg μ V := lintegral_mono (fun y => (exp_bounds B hB _).1)
  · apply ne_of_lt
    calc Zg μ V ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp B) ∂(Measure.pi μ) := lintegral_mono (fun y => (exp_bounds B hB _).2)
      _ < ∞ := by simp

lemma meas_exp (hV : Measurable V) : Measurable (fun x => ENNReal.ofReal (Real.exp (V x))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV)

lemma lint_nu (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (hV : Measurable V) :
    ∫⁻ x, F x ∂(tilt (Measure.pi μ) V) =
      (Zg μ V)⁻¹ * ∫⁻ x, F x * ENNReal.ofReal (Real.exp (V x)) ∂(Measure.pi μ) := by
  unfold tilt Zg
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (meas_exp hV) hF]
  simp only [smul_eq_mul, Pi.mul_apply, mul_comm (ENNReal.ofReal _)]

lemma lint_K (x : Fin n → A) (i : Fin n) (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (hV : Measurable V) :
    ∫⁻ z, F z ∂(Kr μ V x i) =
      (Zi μ V x i)⁻¹ * ∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i) := by
  unfold Kr conditionalLaw tilt Zi
  rw [lintegral_map hF (measurable_update x (a := i)), lintegral_smul_measure]
  have h := lintegral_withDensity_eq_lintegral_mul (μ i)
    (f := fun y => ENNReal.ofReal (Real.exp (V (Function.update x i y))))
    ((meas_exp hV).comp (measurable_update x (a := i))) (hF.comp (measurable_update x (a := i)))
  simp only [Function.comp_def, Pi.mul_apply] at h
  rw [h]
  simp only [smul_eq_mul, mul_comm (ENNReal.ofReal _)]

lemma Kr_update (x : Fin n → A) (i : Fin n) (y : A) : Kr μ V (Function.update x i y) i = Kr μ V x i := by
  unfold Kr conditionalLaw
  simp only [Function.update_idem]

lemma Zi_update (x : Fin n → A) (i : Fin n) (y : A) : Zi μ V (Function.update x i y) i = Zi μ V x i := by
  unfold Zi
  simp only [Function.update_idem]

/-- key disintegration identity -/
lemma key (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (i : Fin n)
    (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (s : (Fin n → A) → ℝ≥0∞) (hs : Measurable s)
    (hsi : ∀ x y, s (Function.update x i y) = s x)
    (hK : Measurable (fun x => ∫⁻ z, F z ∂(Kr μ V x i))) :
    ∫⁻ x, (∫⁻ z, F z ∂(Kr μ V x i)) * s x ∂(tilt (Measure.pi μ) V) =
      ∫⁻ x, F x * s x ∂(tilt (Measure.pi μ) V) := by
  rw [lint_nu (fun x => (∫⁻ z, F z ∂(Kr μ V x i)) * s x) (hK.mul hs) hV,
    lint_nu (fun x => F x * s x) (hF.mul hs) hV]
  congr 1
  rcases isEmpty_or_nonempty (Fin n → A) with he | ⟨⟨x0⟩⟩
  · simp [lintegral_of_isEmpty]
  have hm1 : Measurable (fun x => (∫⁻ z, F z ∂(Kr μ V x i)) * s x * ENNReal.ofReal (Real.exp (V x))) :=
    (hK.mul hs).mul (meas_exp hV)
  have hm2 : Measurable (fun x => F x * s x * ENNReal.ofReal (Real.exp (V x))) := (hF.mul hs).mul (meas_exp hV)
  rw [lintegral_eq_lmarginal_univ x0, lintegral_eq_lmarginal_univ x0,
    ← Finset.insert_erase (Finset.mem_univ i),
    lmarginal_insert' _ hm1 (Finset.notMem_erase i _), lmarginal_insert' _ hm2 (Finset.notMem_erase i _)]
  congr 1
  funext x
  obtain ⟨hz0, hzt⟩ := Zi_pos (μ := μ) B hB hV x i
  simp only [Kr_update, hsi]
  rw [lint_K x i F hF hV]
  have hme : Measurable (fun y => ENNReal.ofReal (Real.exp (V (Function.update x i y)))) :=
    (meas_exp hV).comp (measurable_update x (a := i))
  have hmF : Measurable (fun y => F (Function.update x i y) *
      ENNReal.ofReal (Real.exp (V (Function.update x i y)))) :=
    (hF.comp (measurable_update x (a := i))).mul hme
  rw [lintegral_const_mul _ hme]
  have e2 : ∀ y, F (Function.update x i y) * s x * ENNReal.ofReal (Real.exp (V (Function.update x i y))) =
      s x * (F (Function.update x i y) * ENNReal.ofReal (Real.exp (V (Function.update x i y)))) := by
    intro y; ring
  simp_rw [e2]
  rw [lintegral_const_mul _ hmF]
  change (Zi μ V x i)⁻¹ * _ * s x * Zi μ V x i = _
  calc (Zi μ V x i)⁻¹ * (∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)) * s x * Zi μ V x i
      = s x * (∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)) * ((Zi μ V x i)⁻¹ * Zi μ V x i) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hz0 hzt, mul_one]


lemma lintK_meas (hV : Measurable V) (i : Fin n) (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun x => ∫⁻ z, F z ∂(Kr μ V x i)) := by
  have e : (fun x => ∫⁻ z, F z ∂(Kr μ V x i)) = fun x => (Zi μ V x i)⁻¹ *
      ∫⁻ y, F (Function.update x i y) * ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i) :=
    funext (fun x => lint_K x i F hF hV)
  rw [e]
  apply Measurable.mul
  · unfold Zi
    exact (Measurable.lintegral_prod_right'
      (f := fun p : (Fin n → A) × A => ENNReal.ofReal (Real.exp (V (Function.update p.1 i p.2))))
      ((meas_exp hV).comp (measurable_update' (a := i)))).inv
  · exact Measurable.lintegral_prod_right'
      (f := fun p : (Fin n → A) × A => F (Function.update p.1 i p.2) *
        ENNReal.ofReal (Real.exp (V (Function.update p.1 i p.2))))
      ((hF.comp (measurable_update' (a := i))).mul ((meas_exp hV).comp (measurable_update' (a := i))))

lemma Kr_meas (hV : Measurable V) (i : Fin n) : Measurable (fun x => Kr μ V x i) :=
  Measure.measurable_of_measurable_coe _ (fun E hE => by
    have := lintK_meas (μ := μ) hV i (E.indicator 1) (measurable_one.indicator hE)
    simpa [lintegral_indicator_one hE] using this)

variable (μ V) in
/-- kernel average of a density: the conditional expectation given the other coordinates -/
def psi (φ : (Fin n → A) → ℝ≥0∞) (i : Fin n) (x : Fin n → A) : ℝ≥0∞ := ∫⁻ z, φ z ∂(Kr μ V x i)

lemma psi_update (φ : (Fin n → A) → ℝ≥0∞) (i : Fin n) (x : Fin n → A) (y : A) :
    psi μ V φ i (Function.update x i y) = psi μ V φ i x := by
  unfold psi; rw [Kr_update]

lemma psi_meas (hV : Measurable V) (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ) (i : Fin n) :
    Measurable (psi μ V φ i) := lintK_meas hV i φ hφ

lemma bind_eq (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V)
    (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ) (i : Fin n) :
    ((tilt (Measure.pi μ) V).withDensity φ).bind (fun x => Kr μ V x i) =
      (tilt (Measure.pi μ) V).withDensity (psi μ V φ i) := by
  ext E hE
  have hkE : Measurable (fun x => Kr μ V x i E) := (Measure.measurable_coe hE).comp (Kr_meas hV i)
  rw [Measure.bind_apply hE (Kr_meas hV i).aemeasurable, withDensity_apply _ hE,
    lintegral_withDensity_eq_lintegral_mul _ hφ hkE, ← lintegral_indicator hE]
  have h1 := key (μ := μ) B hB hV i φ hφ (fun x => Kr μ V x i E) hkE (fun x y => by simp only [Kr_update])
    (lintK_meas (μ := μ) hV i φ hφ)
  have h2 := key (μ := μ) B hB hV i (E.indicator 1) (measurable_one.indicator hE) (psi μ V φ i) (psi_meas hV φ hφ i)
    (psi_update φ i) (lintK_meas (μ := μ) hV i _ (measurable_one.indicator hE))
  simp only [lintegral_indicator_one hE] at h2
  have e3 : ∀ x, E.indicator 1 x * psi μ V φ i x = E.indicator (psi μ V φ i) x := by
    intro x; by_cases hx : x ∈ E <;> simp [hx]
  simp only [e3] at h2
  simp only [Pi.mul_apply]
  rw [← h2, ← h1]
  unfold psi
  congr 1; funext x; ring

lemma glauber_eq (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V)
    (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ) :
    glauberStep μ V ((tilt (Measure.pi μ) V).withDensity φ) =
      (tilt (Measure.pi μ) V).withDensity (fun x => ENNReal.ofReal (1 / (n : ℝ)) * ∑ i, psi μ V φ i x) := by
  unfold glauberStep
  have hb : ∀ i, ((tilt (Measure.pi μ) V).withDensity φ).bind (fun x =>
      (conditionalLaw μ V x i).map (fun y => Function.update x i y)) =
      (tilt (Measure.pi μ) V).withDensity (psi μ V φ i) := fun i => bind_eq B hB hV φ hφ i
  simp only [hb]
  ext E hE
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, withDensity_apply _ hE,
    lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => psi_meas hV φ hφ i)),
    lintegral_finsetSum _ (fun i _ => psi_meas hV φ hφ i), smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [withDensity_apply _ hE]

lemma Kr_prob (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (x : Fin n → A) (i : Fin n) :
    IsProbabilityMeasure (Kr μ V x i) := by
  constructor
  have h := lint_K (μ := μ) x i (fun _ => 1) measurable_const hV
  simp only [one_mul] at h
  rw [← lintegral_one, h]
  obtain ⟨h0, ht⟩ := Zi_pos (μ := μ) B hB hV x i
  exact ENNReal.inv_mul_cancel h0 ht

lemma fiber {X : Type} [MeasurableSpace X] (K : Measure X) [IsProbabilityMeasure K] (g : X → ℝ≥0∞)
    (hg : Measurable g) (ha : ∫⁻ z, g z ∂K ≠ ∞) :
    ∫⁻ z, ENNReal.ofReal (klFun (g z).toReal) ∂K =
      ENNReal.ofReal (klFun (∫⁻ z, g z ∂K).toReal) +
        ∫⁻ z, ENNReal.ofReal ((∫⁻ z, g z ∂K).toReal * klFun ((g z).toReal / (∫⁻ z, g z ∂K).toReal)) ∂K := by
  set a := (∫⁻ z, g z ∂K).toReal with ha_def
  have hfm : Measurable (fun z => (g z).toReal) := hg.ennreal_toReal
  have hlt : ∀ᵐ z ∂K, g z < ∞ := ae_lt_top hg ha
  have hint : Integrable (fun z => (g z).toReal) K := integrable_toReal_of_lintegral_ne_top hg.aemeasurable ha
  have hia : ∫ z, (g z).toReal ∂K = a := integral_toReal hg.aemeasurable hlt
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  rcases ha0.eq_or_lt with h0 | hpos
  · -- a = 0
    have hz : (fun z => (g z).toReal) =ᵐ[K] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg (fun z => ENNReal.toReal_nonneg) hint, hia, ← h0]
    rw [← h0]
    have e1 : ∫⁻ z, ENNReal.ofReal (klFun (g z).toReal) ∂K = ∫⁻ _z, ENNReal.ofReal (klFun 0) ∂K :=
      lintegral_congr_ae (hz.mono (fun z hz => by simp only [Pi.zero_apply] at hz; simp only [hz]))
    rw [e1]; simp [klFun]
  · -- a > 0
    have hpt : ∀ z, klFun (g z).toReal = a * klFun ((g z).toReal / a) +
        (klFun a + ((g z).toReal - a) * Real.log a) := by
      intro z
      have hf0 : 0 ≤ (g z).toReal := ENNReal.toReal_nonneg
      unfold klFun
      rcases hf0.eq_or_lt with hf | hf
      · rw [← hf]; simp; ring
      · rw [Real.log_div hf.ne' hpos.ne']; field_simp; ring
    have hu0 : ∀ z, 0 ≤ a * klFun ((g z).toReal / a) :=
      fun z => mul_nonneg ha0 (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ha0))
    have hwi : Integrable (fun z => klFun a + ((g z).toReal - a) * Real.log a) K :=
      (integrable_const _).add ((hint.sub (integrable_const a)).mul_const _)
    have hi2 : Integrable (fun z => ((g z).toReal - a) * Real.log a) K := (hint.sub (integrable_const a)).mul_const _
    have hz2 : ∫ z, ((g z).toReal - a) * Real.log a ∂K = 0 := by
      rw [integral_mul_const, integral_sub hint (integrable_const a), hia, integral_const]; simp
    have hwint : ∫ z, (klFun a + ((g z).toReal - a) * Real.log a) ∂K = klFun a := by
      rw [integral_add (integrable_const _) hi2, hz2, integral_const]; simp
    have hum : AEStronglyMeasurable (fun z => a * klFun ((g z).toReal / a)) K :=
      (Measurable.const_mul (by unfold klFun; fun_prop) a).aestronglyMeasurable
    simp_rw [hpt]
    by_cases hu : Integrable (fun z => a * klFun ((g z).toReal / a)) K
    · have hs : Integrable (fun z => a * klFun ((g z).toReal / a) + (klFun a + ((g z).toReal - a) * Real.log a)) K :=
        hu.add hwi
      have hs0 : 0 ≤ᵐ[K] fun z => a * klFun ((g z).toReal / a) + (klFun a + ((g z).toReal - a) * Real.log a) :=
        ae_of_all _ (fun z => by show (0:ℝ) ≤ _ + _; rw [← hpt]; exact klFun_nonneg ENNReal.toReal_nonneg)
      rw [← ofReal_integral_eq_lintegral_ofReal hs hs0, ← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ hu0),
        integral_add hu hwi, hwint, add_comm, ENNReal.ofReal_add (klFun_nonneg ha0) (integral_nonneg hu0)]
    · have h1 : ∫⁻ z, ENNReal.ofReal (a * klFun ((g z).toReal / a)) ∂K = ∞ := by
        by_contra hne
        exact hu ((lintegral_ofReal_ne_top_iff_integrable hum (ae_of_all _ hu0)).mp hne)
      have h2 : ∫⁻ z, ENNReal.ofReal (a * klFun ((g z).toReal / a) +
          (klFun a + ((g z).toReal - a) * Real.log a)) ∂K = ∞ := by
        by_contra hne
        have hs0 : 0 ≤ᵐ[K] fun z => a * klFun ((g z).toReal / a) + (klFun a + ((g z).toReal - a) * Real.log a) :=
          ae_of_all _ (fun z => by show (0:ℝ) ≤ _ + _; rw [← hpt]; exact klFun_nonneg ENNReal.toReal_nonneg)
        have hi := (lintegral_ofReal_ne_top_iff_integrable (hum.add hwi.aestronglyMeasurable) hs0).mp hne
        exact hu (by simpa using hi.sub hwi)
      rw [h1, h2]; simp

lemma psi_lint (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ)
    (i : Fin n) : ∫⁻ x, psi μ V φ i x ∂(tilt (Measure.pi μ) V) = ∫⁻ x, φ x ∂(tilt (Measure.pi μ) V) := by
  have h := key (μ := μ) B hB hV i φ hφ (fun _ => 1) measurable_const (fun _ _ => rfl) (lintK_meas hV i φ hφ)
  simp only [mul_one] at h
  exact h

lemma chain (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ)
    (hφ1 : ∫⁻ x, φ x ∂(tilt (Measure.pi μ) V) ≠ ∞) (i : Fin n) :
    ∫⁻ x, ENNReal.ofReal (klFun (φ x).toReal) ∂(tilt (Measure.pi μ) V) =
      ∫⁻ x, ENNReal.ofReal (klFun (psi μ V φ i x).toReal) ∂(tilt (Measure.pi μ) V) +
      ∫⁻ x, ENNReal.ofReal ((psi μ V φ i x).toReal * klFun ((φ x).toReal / (psi μ V φ i x).toReal))
        ∂(tilt (Measure.pi μ) V) := by
  have hpm := psi_meas (μ := μ) hV φ hφ i
  have hFm : Measurable (fun z => ENNReal.ofReal (klFun (φ z).toReal)) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp hφ.ennreal_toReal)
  have hHm : Measurable (fun z => ENNReal.ofReal ((psi μ V φ i z).toReal *
      klFun ((φ z).toReal / (psi μ V φ i z).toReal))) :=
    ENNReal.measurable_ofReal.comp (hpm.ennreal_toReal.mul
      (measurable_klFun.comp (hφ.ennreal_toReal.div hpm.ennreal_toReal)))
  have hPm : Measurable (fun z => ENNReal.ofReal (klFun (psi μ V φ i z).toReal)) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp hpm.ennreal_toReal)
  have h1 := key (μ := μ) B hB hV i _ hFm (fun _ => 1) measurable_const (fun _ _ => rfl) (lintK_meas hV i _ hFm)
  have h2 := key (μ := μ) B hB hV i _ hHm (fun _ => 1) measurable_const (fun _ _ => rfl) (lintK_meas hV i _ hHm)
  simp only [mul_one] at h1 h2
  have hlt : ∀ᵐ x ∂(tilt (Measure.pi μ) V), psi μ V φ i x < ∞ :=
    ae_lt_top hpm (by rw [psi_lint B hB hV φ hφ i]; exact hφ1)
  rw [← h1, ← h2, ← lintegral_add_left hPm]
  apply lintegral_congr_ae
  filter_upwards [hlt] with x hx
  have := Kr_prob (μ := μ) B hB hV x i
  have hf := fiber (Kr μ V x i) φ hφ hx.ne
  rw [hf]
  congr 1
  have hc : ∀ y, psi μ V φ i (Function.update x i y) = ∫⁻ z, φ z ∂(Kr μ V x i) :=
    fun y => psi_update φ i x y
  generalize (∫⁻ z, φ z ∂(Kr μ V x i)) = c at hc ⊢
  have hgm : Measurable (fun z => ENNReal.ofReal (c.toReal * klFun ((φ z).toReal / c.toReal))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_klFun.comp (hφ.ennreal_toReal.div measurable_const)))
  have hu : Measurable (fun y => Function.update x i y) := measurable_update x (a := i)
  rw [show Kr μ V x i = (conditionalLaw μ V x i).map (fun y => Function.update x i y) from rfl,
    lintegral_map hgm hu, lintegral_map hHm hu]
  congr 1; funext y
  rw [hc]

lemma nu_prob (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) : IsProbabilityMeasure (tilt (Measure.pi μ) V) := by
  constructor
  rw [← lintegral_one, lint_nu (fun _ => 1) measurable_const hV]
  simp only [one_mul]
  exact ENNReal.inv_mul_cancel (Zg_pos (μ := μ) B hB).1 (Zg_pos (μ := μ) B hB).2

variable (A) in
/-- sets invariant under changing coordinate `i` -/
def invSigma (i : Fin n) : MeasurableSpace (Fin n → A) where
  MeasurableSet' S := ∀ x y, (Function.update x i y ∈ S ↔ x ∈ S)
  measurableSet_empty := by simp
  measurableSet_compl S h := by intro x y; simp only [Set.mem_compl_iff]; rw [h x y]
  measurableSet_iUnion f hf := by
    intro x y; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, (hf k x y).1 hk⟩, fun ⟨k, hk⟩ => ⟨k, (hf k x y).2 hk⟩⟩

omit hμ in
lemma outside_le_inv (i : Fin n) : outsideSigma (A := A) i ≤ invSigma A i := by
  unfold outsideSigma
  refine iSup_le (fun j => ?_)
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  intro x y
  simp only [Set.mem_preimage, Function.update_of_ne j.2]

omit hμ in
lemma outside_le_pi (i : Fin n) : outsideSigma (A := A) i ≤ MeasurableSpace.pi :=
  iSup_le (fun j => (measurable_pi_apply j.val).comap_le)

omit hμ in
lemma meas_outside (i : Fin n) (g : (Fin n → A) → ℝ≥0∞) (hg : Measurable g)
    (hgi : ∀ x y, g (Function.update x i y) = g x) (a0 : A) : Measurable[outsideSigma i] g := by
  have hr : Measurable[outsideSigma i] (fun x : Fin n → A => Function.update x i a0) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (⨆ j, MeasurableSpace.comap (fun b : Fin n → A => b j) _) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le (fun j => ?_)
    rw [MeasurableSpace.comap_comp]
    by_cases h : j = i
    · subst h
      have e : ((fun b : Fin n → A => b j) ∘ fun x => Function.update x j a0) = fun _ => a0 := by
        funext x; simp
      rw [e]
      intro S hS
      obtain ⟨T, hT, rfl⟩ := hS
      by_cases ha : a0 ∈ T
      · have : (fun _ : Fin n → A => a0) ⁻¹' T = Set.univ := by ext x; simp [ha]
        rw [this]; exact @MeasurableSet.univ _ (outsideSigma j)
      · have : (fun _ : Fin n → A => a0) ⁻¹' T = ∅ := by ext x; simp [ha]
        rw [this]; exact @MeasurableSet.empty _ (outsideSigma j)
    · have e : ((fun b : Fin n → A => b j) ∘ fun x => Function.update x i a0) = fun b => b j := by
        funext x; simp [Function.update_of_ne h]
      rw [e]
      exact le_iSup (fun j' : {j' : Fin n // j' ≠ i} =>
        MeasurableSpace.comap (fun x : Fin n → A => x j'.val) inferInstance) ⟨j, h⟩
  have e : g = g ∘ (fun x => Function.update x i a0) := funext (fun x => (hgi x a0).symm)
  rw [e]
  exact hg.comp hr

lemma condexp_psi (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (φ : (Fin n → A) → ℝ≥0∞)
    (hφ : Measurable φ) (hφ1 : ∫⁻ x, φ x ∂(tilt (Measure.pi μ) V) ≠ ∞) (i : Fin n) :
    (fun x => (psi μ V φ i x).toReal) =ᵐ[tilt (Measure.pi μ) V]
      (tilt (Measure.pi μ) V)[(fun x => (φ x).toReal) | outsideSigma i] := by
  obtain ⟨a0⟩ := nonempty_of_isProbabilityMeasure (μ i)
  have := nu_prob (μ := μ) B hB hV
  have hpm := psi_meas (μ := μ) hV φ hφ i
  have hp1 : ∫⁻ x, psi μ V φ i x ∂(tilt (Measure.pi μ) V) ≠ ∞ := by rw [psi_lint B hB hV φ hφ i]; exact hφ1
  have hltp : ∀ᵐ x ∂(tilt (Measure.pi μ) V), psi μ V φ i x < ∞ := ae_lt_top hpm hp1
  have hltf : ∀ᵐ x ∂(tilt (Measure.pi μ) V), φ x < ∞ := ae_lt_top hφ hφ1
  refine ae_eq_condExp_of_forall_setIntegral_eq (outside_le_pi i)
    (integrable_toReal_of_lintegral_ne_top hφ.aemeasurable hφ1) ?_ ?_ ?_
  · intro S _ _
    exact (integrable_toReal_of_lintegral_ne_top hpm.aemeasurable hp1).integrableOn
  · intro S hS _
    have hSm : MeasurableSet S := outside_le_pi i S hS
    have hinv : ∀ x y, (Function.update x i y ∈ S ↔ x ∈ S) := outside_le_inv i S hS
    have h := key (μ := μ) B hB hV i φ hφ (S.indicator 1) (measurable_one.indicator hSm)
      (fun x y => by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hinv x y).2 hx)]; rfl
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx ((hinv x y).1 h))]) (lintK_meas hV i φ hφ)
    rw [integral_toReal hpm.aemeasurable.restrict (ae_restrict_of_ae hltp),
      integral_toReal hφ.aemeasurable.restrict (ae_restrict_of_ae hltf)]
    congr 1
    rw [← lintegral_indicator hSm, ← lintegral_indicator hSm]
    have e1 : ∀ (g : (Fin n → A) → ℝ≥0∞) x, g x * S.indicator 1 x = S.indicator g x := by
      intro g x; by_cases hx : x ∈ S <;> simp [hx]
    change ∫⁻ x, psi μ V φ i x * S.indicator 1 x ∂(tilt (Measure.pi μ) V) = _ at h
    simp only [e1] at h
    exact h
  · exact (meas_outside i _ hpm (psi_update φ i) a0).ennreal_toReal.aestronglyMeasurable

omit hμ in
lemma Kr_n1 (hn : n = 1) (x x' : Fin n → A) (i : Fin n) : Kr μ V x i = Kr μ V x' i := by
  have e : ∀ y, Function.update x i y = Function.update x' i y := by
    intro y; funext j
    have : j = i := by subst hn; exact Subsingleton.elim j i
    subst this; simp
  unfold Kr conditionalLaw
  simp only [e]

lemma klScalar_eq_klFun : klScalar = klFun := by funext x; unfold klScalar klFun; ring

theorem contraction (hn : 0 < n) (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (C : ℝ) (hC : 1 ≤ C)
    (hATE : ATE (tilt (Measure.pi μ) V) C) (ξ : Measure (Fin n → A)) [IsProbabilityMeasure ξ]
    (hac : ξ ≪ tilt (Measure.pi μ) V) :
    klDiv (glauberStep μ V ξ) (tilt (Measure.pi μ) V) ≤
      ENNReal.ofReal (1 - 1 / (C * n)) * klDiv ξ (tilt (Measure.pi μ) V) := by
  set ν := tilt (Measure.pi μ) V with hν_def
  have hνp := nu_prob (μ := μ) B hB hV
  set φ := ξ.rnDeriv ν with hφ_def
  have hφ : Measurable φ := Measure.measurable_rnDeriv ξ ν
  have hξ : ν.withDensity φ = ξ := Measure.withDensity_rnDeriv_eq ξ ν hac
  have hφ1 : ∫⁻ x, φ x ∂ν = 1 := by
    have := congrArg (fun m : Measure (Fin n → A) => m Set.univ) hξ
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at this
    exact this
  have hφne : ∫⁻ x, φ x ∂ν ≠ ∞ := by rw [hφ1]; simp
  set Φ := fun x => ENNReal.ofReal (1 / (n : ℝ)) * ∑ i, psi μ V φ i x with hΦ_def
  have hG : glauberStep μ V ξ = ν.withDensity Φ := by rw [← hξ]; exact glauber_eq B hB hV φ hφ
  have hpm : ∀ i, Measurable (psi μ V φ i) := fun i => psi_meas (μ := μ) hV φ hφ i
  have hpl : ∀ i, ∫⁻ x, psi μ V φ i x ∂ν = ∫⁻ x, φ x ∂ν := fun i => psi_lint (μ := μ) B hB hV φ hφ i
  have hsm : Measurable (fun x => ∑ i, psi μ V φ i x) := Finset.measurable_sum _ (fun i _ => hpm i)
  have hΦm : Measurable Φ := measurable_const.mul hsm
  have hΦ1 : ∫⁻ x, Φ x ∂ν ≠ ∞ := by
    simp only [Φ]
    rw [lintegral_const_mul _ hsm, lintegral_finsetSum _ (fun i _ => hpm i)]
    simp only [hpl, hφ1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top n)
  have : IsFiniteMeasure (ν.withDensity Φ) := isFiniteMeasure_withDensity hΦ1
  have KL0 : klDiv ξ ν = ∫⁻ x, ENNReal.ofReal (klFun (φ x).toReal) ∂ν := klDiv_eq_lintegral_klFun_of_ac hac
  have KL1 : klDiv (ν.withDensity Φ) ν = ∫⁻ x, ENNReal.ofReal (klFun (Φ x).toReal) ∂ν := by
    rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous ν Φ)]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity ν hΦm] with x hx
    rw [hx]
  have hlt : ∀ᵐ x ∂ν, ∀ i, psi μ V φ i x < ∞ :=
    ae_all_iff.mpr (fun i => ae_lt_top (hpm i) (by rw [hpl i]; exact hφne))
  have hPm : ∀ i, Measurable (fun x => ENNReal.ofReal (klFun (psi μ V φ i x).toReal)) :=
    fun i => ENNReal.measurable_ofReal.comp (measurable_klFun.comp (hpm i).ennreal_toReal)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ : klDiv (ν.withDensity Φ) ν ≤
      ENNReal.ofReal (1 / (n : ℝ)) * ∑ i, ∫⁻ x, ENNReal.ofReal (klFun (psi μ V φ i x).toReal) ∂ν := by
    rw [KL1, ← lintegral_finsetSum _ (fun i _ => hPm i),
      ← lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => hPm i))]
    apply lintegral_mono_ae
    filter_upwards [hlt] with x hx
    have hsum : (Φ x).toReal = ∑ i, (1 / (n : ℝ)) • (psi μ V φ i x).toReal := by
      simp only [Φ]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum (fun i _ => (hx i).ne),
        Finset.mul_sum]
      simp only [smul_eq_mul]
    have hw : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hjen := convexOn_klFun.map_sum_le (t := Finset.univ) (w := fun _ => 1 / (n : ℝ))
      (p := fun i => (psi μ V φ i x).toReal) (fun i _ => by positivity) hw
      (fun i _ => Set.mem_Ici.mpr ENNReal.toReal_nonneg)
    rw [hsum]
    calc ENNReal.ofReal (klFun (∑ i, (1 / (n : ℝ)) • (psi μ V φ i x).toReal))
        ≤ ENNReal.ofReal (∑ i, (1 / (n : ℝ)) • klFun (psi μ V φ i x).toReal) := ENNReal.ofReal_le_ofReal hjen
      _ = ENNReal.ofReal (1 / (n : ℝ)) * ∑ i, ENNReal.ofReal (klFun (psi μ V φ i x).toReal) := by
        simp only [smul_eq_mul]
        rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => klFun_nonneg ENNReal.toReal_nonneg)]
  rw [hG, KL0]
  set E := ∫⁻ x, ENNReal.ofReal (klFun (φ x).toReal) ∂ν with hE_def
  set P := fun i => ∫⁻ x, ENNReal.ofReal (klFun (psi μ V φ i x).toReal) ∂ν with hP_def
  set CE := fun i => ∫⁻ x, ENNReal.ofReal ((psi μ V φ i x).toReal * klFun ((φ x).toReal / (psi μ V φ i x).toReal)) ∂ν
    with hCE_def
  have hch : ∀ i, E = P i + CE i := fun i => chain (μ := μ) B hB hV φ hφ hφne i
  have hent : entropy ν (fun x => (φ x).toReal) = E := by
    unfold entropy
    have hm : ∫ x, (φ x).toReal ∂ν = 1 := by
      rw [integral_toReal hφ.aemeasurable (ae_lt_top hφ hφne), hφ1]; simp
    simp only [hm, one_mul, div_one, klScalar_eq_klFun]
    rfl
  have hce : ∀ i, conditionalEntropy ν (fun x => (φ x).toReal) i = CE i := by
    intro i
    unfold conditionalEntropy
    apply lintegral_congr_ae
    filter_upwards [condexp_psi (μ := μ) B hB hV φ hφ hφne i] with x hx
    rw [← hx, klScalar_eq_klFun]
  have hate := hATE (fun x => (φ x).toReal) hφ.ennreal_toReal
    (integrable_toReal_of_lintegral_ne_top hφ.aemeasurable hφne) (fun x => ENNReal.toReal_nonneg)
  rw [hent] at hate
  simp only [hce] at hate
  by_cases hfac : 0 < 1 - 1 / (C * n)
  · by_cases hEt : E = ∞
    · rw [hEt, ENNReal.mul_top (by simpa using hfac)]; exact le_top
    · have hPf : ∀ i, P i ≠ ∞ := fun i => ne_top_of_le_ne_top hEt (by rw [hch i]; exact le_self_add)
      have hCf : ∀ i, CE i ≠ ∞ := fun i => ne_top_of_le_ne_top hEt (by rw [hch i]; exact le_add_self)
      refine hJ.trans ?_
      have hreal : ∀ i, E.toReal = (P i).toReal + (CE i).toReal := by
        intro i; rw [hch i, ENNReal.toReal_add (hPf i) (hCf i)]
      have hater : E.toReal ≤ C * ∑ i, (CE i).toReal := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr (fun i _ => hCf i))) hate
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_sum (fun i _ => hCf i)] at this
      have lhs : ENNReal.ofReal (1 / (n : ℝ)) * ∑ i, P i = ENNReal.ofReal (1 / (n : ℝ) * ∑ i, (P i).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
        congr 1; refine Finset.sum_congr rfl (fun i _ => ?_); rw [ENNReal.ofReal_toReal (hPf i)]
      have rhs : ENNReal.ofReal (1 - 1 / (C * n)) * E = ENNReal.ofReal ((1 - 1 / (C * n)) * E.toReal) := by
        rw [ENNReal.ofReal_mul hfac.le, ENNReal.ofReal_toReal hEt]
      rw [lhs, rhs]
      apply ENNReal.ofReal_le_ofReal
      have hsumP : ∑ i, (P i).toReal = n * E.toReal - ∑ i, (CE i).toReal := by
        have : ∑ i, (P i).toReal = ∑ i, (E.toReal - (CE i).toReal) :=
          Finset.sum_congr rfl (fun i _ => by rw [hreal i]; ring)
        rw [this, Finset.sum_sub_distrib]; simp
      rw [hsumP]
      have hC0 : 0 < C := by linarith
      set S := ∑ i, (CE i).toReal
      have hSe : E.toReal / C ≤ S := by rw [div_le_iff₀ hC0]; linarith
      have e1 : 1 / (n : ℝ) * (n * E.toReal - S) = E.toReal - S / n := by field_simp
      have e2 : (1 - 1 / (C * n)) * E.toReal = E.toReal - (E.toReal / C) / n := by field_simp
      rw [e1, e2]
      have : (E.toReal / C) / n ≤ S / n := div_le_div_of_nonneg_right hSe hnr.le
      linarith
  · have hn1 : n = 1 := by
      by_contra h
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      apply hfac
      have : 1 / (C * n) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hpsi1 : ∀ i x, psi μ V φ i x = 1 := by
      intro i x
      have hc : ∀ x', psi μ V φ i x' = psi μ V φ i x := fun x' => by unfold psi; rw [Kr_n1 hn1 x' x]
      have h := hpl i
      rw [hφ1] at h
      simp only [hc, lintegral_const, measure_univ, mul_one] at h
      exact h
    refine hJ.trans (le_of_eq_of_le ?_ zero_le)
    have hz : ∀ i, ∫⁻ x, ENNReal.ofReal (klFun (psi μ V φ i x).toReal) ∂ν = 0 := by
      intro i; simp only [hpsi1, ENNReal.toReal_one, klFun_one, ENNReal.ofReal_zero, lintegral_zero]
    rw [Finset.sum_congr rfl (fun i _ => hz i), Finset.sum_const_zero, mul_zero]

end Base
end TFIMPhaseDiagram.Classical.GKL

open TFIMPhaseDiagram.Classical in
theorem solution {n : ℕ} (hn : 0 < n) {A : Type} [MeasurableSpace A]
    (μ : Fin n → Measure A) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (V : (Fin n → A) → ℝ) (hV : Measurable V) (B : ℝ) (hB : ∀ x, |V x| ≤ B)
    (C : ℝ) (hC : 1 ≤ C) (hATE : ATE (tilt (Measure.pi μ) V) C)
    (ξ : Measure (Fin n → A)) (hξ : IsProbabilityMeasure ξ) (hac : ξ ≪ tilt (Measure.pi μ) V) :
    klDiv (glauberStep μ V ξ) (tilt (Measure.pi μ) V) ≤
      ENNReal.ofReal (1 - 1 / (C * n)) * klDiv ξ (tilt (Measure.pi μ) V) := by
  exact GKL.contraction hn B hB hV C hC hATE ξ hac
