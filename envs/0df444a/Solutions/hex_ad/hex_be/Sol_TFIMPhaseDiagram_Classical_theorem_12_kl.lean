-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_12_kl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:37:34.172025+00:00
-- url     : https://prove2.me/submissions/6c2c43e2-3b09-4de3-865e-1d30b3baa708

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling
import Theorems.hex_e5.hex_c3.Thm_TFIMPhaseDiagram_Classical_theorem_13
import Theorems.hex_9b.hex_6e.Thm_TFIMPhaseDiagram_Classical_lemma_14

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

namespace TFIMPhaseDiagram.Classical.KL12
open TFIMPhaseDiagram.Classical
open scoped Matrix

section Mat
variable {n : ℕ}

def quad (J : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, J i j * x i * x j

def Rset (J : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ r = ∑ i, ∑ j, J i j * x i * x j}

lemma coord_le (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this

lemma Rset_bdd (J : Matrix (Fin n) (Fin n) ℝ) : ∀ r ∈ Rset J, |r| ≤ ∑ i, ∑ j, |J i j| := by
  rintro r ⟨x, hx, rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  have hi := coord_le x i; have hj := coord_le x j
  rw [hx] at hi hj
  rw [abs_mul, abs_mul]
  calc |J i j| * |x i| * |x j| ≤ |J i j| * 1 * 1 := by gcongr
    _ = |J i j| := by ring

lemma Rset_ne (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) : (Rset J).Nonempty :=
  ⟨_, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp, rfl⟩

lemma Rset_bddAbove (J : Matrix (Fin n) (Fin n) ℝ) : BddAbove (Rset J) :=
  ⟨∑ i, ∑ j, |J i j|, fun r hr => (abs_le.mp (Rset_bdd J r hr)).2⟩

lemma Rset_bddBelow (J : Matrix (Fin n) (Fin n) ℝ) : BddBelow (Rset J) :=
  ⟨-∑ i, ∑ j, |J i j|, fun r hr => (abs_le.mp (Rset_bdd J r hr)).1⟩

/-- the smallest Rayleigh quotient -/
def mJ (J : Matrix (Fin n) (Fin n) ℝ) : ℝ := sInf (Rset J)

/-- the shifted, scaled interaction -/
def Jt (lam : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lam • (J - mJ J • (1 : Matrix (Fin n) (Fin n) ℝ))

lemma quad_Jt (lam : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, Jt lam J i j * x i * x j = lam * ((∑ i, ∑ j, J i j * x i * x j) - mJ J * ∑ i, x i * x i) := by
  unfold Jt
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  have : ∀ i, ∑ j, lam * (J i j - mJ J * (if i = j then (1 : ℝ) else 0)) * x i * x j =
      lam * (∑ j, J i j * x i * x j) - lam * mJ J * (x i * x i) := by
    intro i
    rw [show (∑ j, lam * (J i j - mJ J * (if i = j then (1 : ℝ) else 0)) * x i * x j) =
      ∑ j, (lam * (J i j * x i * x j) - lam * mJ J * (if i = j then x i * x j else 0)) by
        refine Finset.sum_congr rfl (fun j _ => ?_); split_ifs <;> ring]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma quad_ge (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mJ J * ∑ i, x i * x i ≤ ∑ i, ∑ j, J i j * x i * x j := by
  by_cases hx : x = 0
  · subst hx; simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have hmem : (∑ i, ∑ j, J i j * u i * u j) ∈ Rset J := ⟨u, hun, rfl⟩
  have hle := csInf_le (Rset_bddBelow J) hmem
  have hsq : ∑ i, x i * x i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    simp [sq]
  have hq : ∑ i, ∑ j, J i j * x i * x j = ‖x‖ ^ 2 * ∑ i, ∑ j, J i j * u i * u j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hu, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [hsq, hq, mul_comm (mJ J)]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

lemma Jt_psd (hn : 0 < n) (lam : ℝ) (hl : 0 ≤ lam) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) :
    (Jt lam J).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian Jt
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hJ.eq]
    simp
  · intro x
    have e : star x ⬝ᵥ (Jt lam J *ᵥ x) = ∑ i, ∑ j, Jt lam J i j * x i * x j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
    rw [e, quad_Jt]
    apply mul_nonneg hl
    have := quad_ge hn J (WithLp.toLp 2 x)
    simp only [PiLp.toLp_apply] at this
    linarith

lemma opNorm_Jt (hn : 0 < n) (lam : ℝ) (hl : 0 ≤ lam) (J : Matrix (Fin n) (Fin n) ℝ) :
    realOpNorm (Jt lam J) = lam * spectralWidth J := by
  have hval : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      |∑ i, ∑ j, Jt lam J i j * x i * x j| = lam * ((∑ i, ∑ j, J i j * x i * x j) - mJ J) := by
    intro x hx
    have hsq : ∑ i, x i * x i = 1 := by
      have := EuclideanSpace.norm_eq x
      rw [hx] at this
      have h2 : ∑ i, ‖x i‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) this
        simp only [one_pow] at this
        rw [this, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      simpa [Real.norm_eq_abs, sq_abs, sq] using h2
    have hge := quad_ge hn J x
    rw [hsq, mul_one] at hge
    rw [quad_Jt, hsq, mul_one, abs_of_nonneg (mul_nonneg hl (by linarith))]
  have hT : {r | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ r = |∑ i, ∑ j, Jt lam J i j * x i * x j|} =
      (fun r => lam * (r - mJ J)) '' Rset J := by
    ext r; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, (hval x hx).symm⟩
    · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hval x hx).symm⟩
  unfold realOpNorm spectralWidth
  change sSup {r | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ r = |∑ i, ∑ j, Jt lam J i j * x i * x j|} = _
  rw [hT]
  have hmono : Monotone (fun r => lam * (r - mJ J)) := fun a b hab => by
    simp only; exact mul_le_mul_of_nonneg_left (by linarith) hl
  have hcont : Continuous (fun r => lam * (r - mJ J)) := by fun_prop
  rw [← hmono.map_csSup_of_continuousAt hcont.continuousAt (Rset_ne hn J) (Rset_bddAbove J)]
  rfl

end Mat
section Emb
variable {M : ℕ}

lemma spin_sq (b : Bool) : spin b * spin b = 1 := by unfold spin; split_ifs <;> norm_num

def phiV (M : ℕ) (σ : Spins M) : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun k => spin (σ k) / Real.sqrt M)

lemma phiV_apply (σ : Spins M) (k : Fin M) : (phiV M σ) k = spin (σ k) / Real.sqrt M := by simp [phiV]

lemma phiV_norm (hM : 0 < M) (σ : Spins M) : ‖phiV M σ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [phiV, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  have : ∀ k : Fin M, spin (σ k) ^ 2 = 1 := fun k => by rw [sq, spin_sq]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel (by exact_mod_cast hM.ne'), Real.sqrt_one]

def phi (hM : 0 < M) (σ : Spins M) : Sphere M := ⟨phiV M σ, phiV_norm hM σ⟩

lemma dot_phi (hM : 0 < M) (σ τ : Spins M) :
    dot (phi hM σ).val (phi hM τ).val = (1 / M) * ∑ k, spin (σ k) * spin (τ k) := by
  unfold dot phi
  simp only [phiV_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (Nat.cast_nonneg M)
  have hpos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg M)]; ring

def Phi {n : ℕ} (hM : 0 < M) (s : Fin n → Spins M) : Fin n → Sphere M := fun i => phi hM (s i)

def Psi {n : ℕ} (x : Fin n → Sphere M) : Fin n → Spins M := fun i k => decide ((x i).val k < 0)

lemma Psi_Phi {n : ℕ} (hM : 0 < M) (s : Fin n → Spins M) : Psi (Phi hM s) = s := by
  funext i k
  simp only [Psi, Phi, phi, phiV_apply]
  have hpos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  cases h : s i k <;> simp [spin, hpos, div_neg_iff, hpos.le, not_lt.mpr (div_nonneg zero_le_one hpos.le)]

lemma Psi_meas {n : ℕ} : Measurable (Psi (n := n) (M := M)) := by
  apply measurable_pi_lambda; intro i
  apply measurable_pi_lambda; intro k
  have hc : Measurable (fun x : Fin n → Sphere M => (x i).val k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))
  have : MeasurableSet {x : Fin n → Sphere M | (x i).val k < 0} := measurableSet_lt hc measurable_const
  exact Measurable.ite this measurable_const measurable_const

lemma sphere_Phi {n : ℕ} (hM : 0 < M) (lam : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → Spins M) :
    sphereInteraction (Jt lam J) (Phi hM s) = lam * cycleInteraction J s - lam * mJ J * n / 2 := by
  unfold sphereInteraction cycleInteraction Phi
  simp only [dot_phi]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hdiag : ∀ i, (1 / (M : ℝ)) * ∑ k, spin (s i k) * spin (s i k) = 1 := by
    intro i; simp only [spin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  unfold Jt
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  have : ∀ i, ∑ j, lam * (J i j - mJ J * (if i = j then (1 : ℝ) else 0)) *
      ((1 / (M : ℝ)) * ∑ k, spin (s i k) * spin (s j k)) =
      lam * (1 / M) * (∑ j, J i j * ∑ k, spin (s i k) * spin (s j k)) - lam * mJ J := by
    intro i
    rw [show (∑ j, lam * (J i j - mJ J * (if i = j then (1 : ℝ) else 0)) *
        ((1 / (M : ℝ)) * ∑ k, spin (s i k) * spin (s j k))) =
        ∑ j, (lam * (1 / M) * (J i j * ∑ k, spin (s i k) * spin (s j k)) -
          lam * mJ J * (if i = j then (1 / (M : ℝ)) * ∑ k, spin (s i k) * spin (s j k) else 0)) by
      refine Finset.sum_congr rfl (fun j _ => ?_); split_ifs <;> ring]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, hdiag, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Emb

section Gen
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

lemma tilt_map (P : Measure X) (f : X → Y) (hf : Measurable f) (U : Y → ℝ) (hU : Measurable U) :
    tilt (P.map f) U = (tilt P (U ∘ f)).map f := by
  have hm : Measurable (fun y => ENNReal.ofReal (Real.exp (U y))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hU)
  unfold tilt
  rw [lintegral_map hm hf, Measure.map_smul]
  congr 1
  ext E hE
  rw [withDensity_apply _ hE, Measure.map_apply hf hE, withDensity_apply _ (hf hE), setLIntegral_map hE hm hf]
  rfl

lemma tilt_add_const (P : Measure X) (U : X → ℝ) (c : ℝ) :
    tilt P (fun x => U x + c) = tilt P U := by
  have hk0 : ENNReal.ofReal (Real.exp c) ≠ 0 := by simp [Real.exp_pos]
  have hkt : ENNReal.ofReal (Real.exp c) ≠ ∞ := ENNReal.ofReal_ne_top
  have e : ∀ x, ENNReal.ofReal (Real.exp (U x + c)) = ENNReal.ofReal (Real.exp (U x)) * ENNReal.ofReal (Real.exp c) := by
    intro x; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ext E hE
  simp only [tilt, Measure.smul_apply, withDensity_apply _ hE, smul_eq_mul, e]
  rw [lintegral_mul_const' _ _ hkt, lintegral_mul_const' _ _ hkt, ENNReal.mul_inv (Or.inr hkt) (Or.inr hk0)]
  calc (∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂P)⁻¹ * (ENNReal.ofReal (Real.exp c))⁻¹ *
        ((∫⁻ x in E, ENNReal.ofReal (Real.exp (U x)) ∂P) * ENNReal.ofReal (Real.exp c))
      = (∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂P)⁻¹ * (∫⁻ x in E, ENNReal.ofReal (Real.exp (U x)) ∂P) *
        ((ENNReal.ofReal (Real.exp c))⁻¹ * ENNReal.ofReal (Real.exp c)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hk0 hkt, mul_one]

lemma kl_map_eq (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] (f : X → Y) (g : Y → X)
    (hf : Measurable f) (hg : Measurable g) (hgf : ∀ x, g (f x) = x) :
    klDiv (a.map f) (b.map f) = klDiv a b := by
  apply le_antisymm (klDiv_map_le a b hf)
  have h := klDiv_map_le (a.map f) (b.map f) hg
  have hid : g ∘ f = id := funext hgf
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hid, Measure.map_id, Measure.map_id] at h

end Gen

section Glauber
variable {n M : ℕ}

lemma run_ac {A : Type} [MeasurableSpace A] (hn : 0 < n) (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (V : (Fin n → A) → ℝ) (hV : Measurable V) (B : ℝ) (hB : ∀ x, |V x| ≤ B)
    (ρ : Measure (Fin n → A)) [IsProbabilityMeasure ρ] (hac : ρ ≪ tilt (Measure.pi μ) V) :
    ∀ t, IsProbabilityMeasure (glauberRun μ V ρ t) ∧ glauberRun μ V ρ t ≪ tilt (Measure.pi μ) V
  | 0 => ⟨by show IsProbabilityMeasure ρ; infer_instance, hac⟩
  | t + 1 => by
    obtain ⟨hp, ha⟩ := run_ac hn μ V hV B hB ρ hac t
    set ν := tilt (Measure.pi μ) V
    set ξ := glauberRun μ V ρ t
    have := GKL.nu_prob (μ := μ) B hB hV
    set φ := ξ.rnDeriv ν
    have hφ : Measurable φ := Measure.measurable_rnDeriv ξ ν
    have hξ : ν.withDensity φ = ξ := Measure.withDensity_rnDeriv_eq ξ ν ha
    have hφ1 : ∫⁻ x, φ x ∂ν = 1 := by
      have := congrArg (fun m : Measure (Fin n → A) => m Set.univ) hξ
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at this
      exact this
    have hG : glauberRun μ V ρ (t + 1) =
        ν.withDensity (fun x => ENNReal.ofReal (1 / (n : ℝ)) * ∑ i, GKL.psi μ V φ i x) := by
      show glauberStep μ V ξ = _
      rw [← hξ]; exact GKL.glauber_eq B hB hV φ hφ
    rw [hG]
    refine ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => GKL.psi_meas hV φ hφ i)),
      lintegral_finsetSum _ (fun i _ => GKL.psi_meas hV φ hφ i)]
    have hpl : ∀ i, ∫⁻ x, GKL.psi μ V φ i x ∂ν = 1 := fun i => by
      rw [GKL.psi_lint (μ := μ) B hB hV φ hφ i, hφ1]
    simp only [hpl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hn',
      ENNReal.ofReal_one]

lemma Phi_update (hM : 0 < M) (s : Fin n → Spins M) (i : Fin n) (σ : Spins M) :
    Function.update (Phi hM s) i (phi hM σ) = Phi hM (Function.update s i σ) := by
  funext j
  by_cases h : j = i
  · subst h; simp [Phi]
  · simp [Phi, Function.update_of_ne h]

lemma glauber_map (hM : 0 < M) (μ : Fin n → Measure (Spins M)) [∀ i, IsProbabilityMeasure (μ i)]
    (V : (Fin n → Spins M) → ℝ) (Vt : (Fin n → Sphere M) → ℝ) (hVt : Measurable Vt) (c : ℝ)
    (hVc : ∀ s, Vt (Phi hM s) = V s + c) (ξ : Measure (Fin n → Spins M)) :
    glauberStep (fun i => (μ i).map (phi hM)) Vt (ξ.map (Phi hM)) = (glauberStep μ V ξ).map (Phi hM) := by
  have hphi : Measurable (phi (M := M) hM) := measurable_of_finite _
  have hPhi : Measurable (Phi (n := n) hM) := measurable_of_finite _
  have : ∀ i, IsProbabilityMeasure ((μ i).map (phi hM)) := fun i => Measure.isProbabilityMeasure_map hphi.aemeasurable
  have hK : ∀ i s, (conditionalLaw (fun i => (μ i).map (phi hM)) Vt (Phi hM s) i).map
      (fun y => Function.update (Phi hM s) i y) =
      ((conditionalLaw μ V s i).map (fun y => Function.update s i y)).map (Phi hM) := by
    intro i s
    have hU : Measurable (fun y => Vt (Function.update (Phi hM s) i y)) := hVt.comp (measurable_update _)
    have e1 : conditionalLaw (fun i => (μ i).map (phi hM)) Vt (Phi hM s) i =
        (conditionalLaw μ V s i).map (phi hM) := by
      unfold conditionalLaw
      rw [tilt_map (μ i) (phi hM) hphi _ hU]
      congr 1
      have e2 : ((fun y => Vt (Function.update (Phi hM s) i y)) ∘ phi hM) =
          fun σ => V (Function.update s i σ) + c := by
        funext σ; simp only [Function.comp_apply, Phi_update, hVc]
      rw [e2, tilt_add_const]
    rw [e1, Measure.map_map (show Measurable (fun y => Function.update (Phi hM s) i y) from measurable_update _) hphi,
      Measure.map_map hPhi (show Measurable (fun y => Function.update s i y) from measurable_of_finite _)]
    congr 1
    funext σ
    simp only [Function.comp_apply, Phi_update]
  unfold glauberStep
  ext E hE
  have hPE : MeasurableSet (Phi hM ⁻¹' E) := hPhi hE
  rw [Measure.map_apply hPhi hE, Measure.smul_apply, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.coe_finsetSum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hKt : Measurable (fun x : Fin n → Sphere M =>
      (conditionalLaw (fun i => (μ i).map (phi hM)) Vt x i).map (fun y => Function.update x i y)) :=
    GKL.Kr_meas (μ := fun i => (μ i).map (phi hM)) hVt i
  have hKE : Measurable (fun x : Fin n → Sphere M =>
      ((conditionalLaw (fun i => (μ i).map (phi hM)) Vt x i).map (fun y => Function.update x i y)) E) :=
    (Measure.measurable_coe hE).comp hKt
  rw [Measure.bind_apply hE hKt.aemeasurable, lintegral_map hKE hPhi,
    Measure.bind_apply hPE (measurable_of_finite _).aemeasurable]
  congr 1
  funext s
  simp only [Function.comp_apply, hK, Measure.map_apply hPhi hE]

end Glauber

section Coupling

lemma coth_gt (x : ℝ) (hx : 0 < x) : 1 < Real.cosh x / Real.sinh x := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  rw [lt_div_iff₀ hs, one_mul]
  have := Real.cosh_sub_sinh x
  have : 0 < Real.exp (-x) := Real.exp_pos _
  linarith

lemma coupling_pos (M : ℕ) (hM : 0 < M) (η : ℝ) (hη : 0 < η) : 0 < coupling M η := by
  unfold coupling
  have hx : 0 < η / M := div_pos hη (by exact_mod_cast hM)
  have := Real.log_pos (coth_gt _ hx)
  linarith

lemma tanh_coupling (M : ℕ) (hM : 0 < M) (η : ℝ) (hη : 0 < η) :
    Real.tanh (coupling M η) = Real.exp (-2 * η / M) := by
  set x := η / M with hx_def
  have hx : 0 < x := div_pos hη (by exact_mod_cast hM)
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  set y := Real.cosh x / Real.sinh x with hy
  have hy1 : 1 < y := coth_gt x hx
  set b := coupling M η with hb
  have hb2 : Real.exp (2 * b) = y := by
    rw [hb]; unfold coupling
    rw [show 2 * (1 / 2 * Real.log (Real.cosh (η / M) / Real.sinh (η / M))) =
      Real.log (Real.cosh (η / M) / Real.sinh (η / M)) by ring, Real.exp_log (by linarith)]
  have htanh : Real.tanh b = (Real.exp (2 * b) - 1) / (Real.exp (2 * b) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he : Real.exp (2 * b) = Real.exp b * Real.exp b := by rw [← Real.exp_add]; ring_nf
    rw [he, Real.exp_neg]
    have hpos : 0 < Real.exp b := Real.exp_pos b
    field_simp
  rw [htanh, hb2, hy]
  have e1 : Real.cosh x - Real.sinh x = Real.exp (-x) := Real.cosh_sub_sinh x
  have e2 : Real.cosh x + Real.sinh x = Real.exp x := Real.cosh_add_sinh x
  rw [div_sub_one hs.ne', div_add_one hs.ne', div_div_div_cancel_right₀ hs.ne', e1, e2,
    ← Real.exp_sub]
  congr 1; rw [hx_def]; ring

lemma coupling_anti (M : ℕ) (hM : 0 < M) (η a : ℝ) (hη : 0 < η) (ha : η ≤ a) : coupling M a ≤ coupling M η := by
  unfold coupling
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set x := η / M
  set x' := a / M
  have hx : 0 < x := div_pos hη hMr
  have hxx : x ≤ x' := div_le_div_of_nonneg_right ha hMr.le
  have hx' : 0 < x' := lt_of_lt_of_le hx hxx
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hs' : 0 < Real.sinh x' := Real.sinh_pos_iff.mpr hx'
  have hkey : Real.cosh x' / Real.sinh x' ≤ Real.cosh x / Real.sinh x := by
    rw [div_le_div_iff₀ hs' hs]
    have := Real.sinh_sub x' x
    have h0 : 0 ≤ Real.sinh (x' - x) := Real.sinh_nonneg_iff.mpr (by linarith)
    linarith
  have h1 : 0 < Real.cosh x' / Real.sinh x' := lt_trans one_pos (coth_gt x' hx')
  have := Real.log_le_log h1 hkey
  linarith

end Coupling

section Cov
variable {M : ℕ}

lemma tilt_prob {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (U : X → ℝ)
    (B : ℝ) (hB : ∀ x, |U x| ≤ B) : IsProbabilityMeasure (tilt P U) := by
  have h0 : ∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂P ≠ 0 := by
    apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-B)) := by simp [Real.exp_pos]
      _ = ∫⁻ _x, ENNReal.ofReal (Real.exp (-B)) ∂P := by simp
      _ ≤ _ := lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hB x)).1))
  have ht : ∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂P ≠ ∞ := by
    apply ne_of_lt
    calc _ ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp B) ∂P :=
          lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hB x)).2))
      _ < ∞ := by simp
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 ht]

lemma dot_bound (u : EuclideanSpace ℝ (Fin M)) (x : Sphere M) : |dot u x.val| ≤ ‖u‖ := by
  have e : dot u x.val = inner ℝ u x.val := by
    unfold dot; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_); simp [mul_comm]
  rw [e]
  calc |inner ℝ u x.val| ≤ ‖u‖ * ‖x.val‖ := abs_real_inner_le_norm _ _
    _ = ‖u‖ := by rw [x.2, mul_one]

lemma dot_meas (u : EuclideanSpace ℝ (Fin M)) : Measurable (fun x : Sphere M => dot u x.val) := by
  unfold dot
  refine Finset.measurable_sum _ (fun k _ => Measurable.const_mul ?_ _)
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.measurable.comp measurable_subtype_coe

lemma sphereCov_le_one (ν : Measure (Sphere M)) [IsProbabilityMeasure ν] : sphereCovNorm ν ≤ 1 := by
  unfold sphereCovNorm
  apply Real.sSup_le _ zero_le_one
  rintro r ⟨u, hu, rfl⟩
  set f := fun x : Sphere M => dot u x.val
  have hfb : ∀ x, |f x| ≤ 1 := fun x => by have := dot_bound u x; rwa [hu] at this
  have hfm : Measurable f := dot_meas u
  have hfi : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable 1
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hfb x))
  have hf2i : Integrable (fun x => f x ^ 2) ν := Integrable.of_bound (hfm.pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      calc |f x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2
        _ = 1 := one_pow 2))
  set m := ∫ y, f y ∂ν
  have hexp : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by funext x; ring
  show ∫ x, (f x - m) ^ 2 ∂ν ≤ 1
  have hA : Integrable (fun x => f x ^ 2 - 2 * m * f x) ν := hf2i.sub (hfi.const_mul _)
  have hB : Integrable (fun x => 2 * m * f x) ν := hfi.const_mul _
  rw [hexp, integral_add hA (integrable_const _), integral_sub hf2i hB, integral_const_mul, integral_const]
  simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, probReal_univ]
  have h2 : ∫ x, f x ^ 2 ∂ν ≤ 1 := by
    calc ∫ x, f x ^ 2 ∂ν ≤ ∫ _x, (1 : ℝ) ∂ν := integral_mono hf2i (integrable_const _) (fun x => by
          show f x ^ 2 ≤ 1
          calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2
            _ = 1 := one_pow 2)
      _ = 1 := by simp
  nlinarith [sq_nonneg m]

lemma finiteLaw_single (q : Spins M → ℝ) (hq : ∀ s, 0 ≤ q s) (a : Spins M) :
    (finiteLaw q) {a} = ENNReal.ofReal (q a) := by
  unfold finiteLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton a), Set.indicator,
    Set.mem_singleton_iff, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma integral_finiteLaw (q : Spins M → ℝ) (hq : ∀ s, 0 ≤ q s) (g : Spins M → ℝ) :
    ∫ s, g s ∂(finiteLaw q) = ∑ s, q s * g s := by
  unfold finiteLaw
  rw [integral_finsetSum_measure (fun s _ => (Integrable.of_finite (μ := Measure.dirac s)).smul_measure
    ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq s), smul_eq_mul]

end Cov

section Cov2
variable {M : ℕ}

lemma lint_finiteLaw (q : Spins M → ℝ) (g : Spins M → ℝ≥0∞) :
    ∫⁻ s, g s ∂(finiteLaw q) = ∑ s, ENNReal.ofReal (q s) * g s := by
  unfold finiteLaw
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma tilt_finiteLaw (p : Spins M → ℝ) (hp : ∀ s, 0 ≤ p s) (U : Spins M → ℝ)
    (hpos : 0 < ∑ s, p s * Real.exp (U s)) :
    tilt (finiteLaw p) U = finiteLaw (normalize (fun s => p s * Real.exp (U s))) := by
  rw [Measure.ext_iff_singleton]
  intro a
  have hn : ∀ s, 0 ≤ normalize (fun s => p s * Real.exp (U s)) s := fun s =>
    div_nonneg (mul_nonneg (hp s) (Real.exp_pos _).le) hpos.le
  rw [finiteLaw_single _ hn a]
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ (measurableSet_singleton a), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, finiteLaw_single p hp a, lint_finiteLaw, smul_eq_mul]
  have hS : ∑ s, ENNReal.ofReal (p s) * ENNReal.ofReal (Real.exp (U s)) =
      ENNReal.ofReal (∑ s, p s * Real.exp (U s)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (hp s) (Real.exp_pos _).le)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [ENNReal.ofReal_mul (hp s)]
  rw [hS]
  unfold normalize
  rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, ENNReal.ofReal_mul (hp a), smul_eq_mul]
  ring

lemma sum_sq_expand (q : Spins M → ℝ) (v : Fin M → ℝ) :
    ∑ σ, q σ * (∑ k, v k * spin (σ k)) ^ 2 =
      ∑ k, ∑ l, v k * v l * ∑ σ, q σ * spin (σ k) * spin (σ l) := by
  calc ∑ σ, q σ * (∑ k, v k * spin (σ k)) ^ 2
      = ∑ σ, ∑ k, ∑ l, v k * v l * (q σ * spin (σ k) * spin (σ l)) := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
    _ = ∑ k, ∑ σ, ∑ l, v k * v l * (q σ * spin (σ k) * spin (σ l)) := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ σ, v k * v l * (q σ * spin (σ k) * spin (σ l)) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = _ := by
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
        rw [Finset.mul_sum]

lemma mean_sq_expand (q : Spins M → ℝ) (v : Fin M → ℝ) :
    (∑ σ, q σ * ∑ k, v k * spin (σ k)) ^ 2 =
      ∑ k, ∑ l, v k * v l * ((∑ σ, q σ * spin (σ k)) * (∑ σ, q σ * spin (σ l))) := by
  have e : ∑ σ, q σ * ∑ k, v k * spin (σ k) = ∑ k, v k * ∑ σ, q σ * spin (σ k) := by
    calc ∑ σ, q σ * ∑ k, v k * spin (σ k) = ∑ σ, ∑ k, v k * (q σ * spin (σ k)) := by
          refine Finset.sum_congr rfl (fun σ _ => ?_); rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_); ring
      _ = ∑ k, ∑ σ, v k * (q σ * spin (σ k)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum])
  rw [e, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

lemma var_sphere (hM : 0 < M) (q : Spins M → ℝ) (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (v : EuclideanSpace ℝ (Fin M)) :
    ∫ x, (dot v x.val - ∫ y, dot v y.val ∂((finiteLaw q).map (phi hM))) ^ 2 ∂((finiteLaw q).map (phi hM)) =
      (∑ k, ∑ l, v k * spinCov q k l * v l) / M := by
  have hφ : Measurable (phi (M := M) hM) := measurable_of_finite _
  have hdm := dot_meas v
  have hsq : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hdot : ∀ σ, dot v (phi hM σ).val = (∑ k, v k * spin (σ k)) / Real.sqrt M := by
    intro σ; unfold dot phi; simp only [phiV_apply]
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun k _ => ?_); ring
  set m0 := ∫ y, dot v y.val ∂((finiteLaw q).map (phi hM)) with hm0_def
  have hm0 : m0 = ∑ σ, q σ * dot v (phi hM σ).val := by
    rw [hm0_def, integral_map hφ.aemeasurable hdm.aestronglyMeasurable, integral_finiteLaw q hq]
  have hg : Measurable (fun x : Sphere M => (dot v x.val - m0) ^ 2) := (hdm.sub measurable_const).pow_const 2
  rw [integral_map hφ.aemeasurable hg.aestronglyMeasurable, integral_finiteLaw q hq, hm0]
  simp only [hdot]
  set a := fun σ : Spins M => ∑ k, v k * spin (σ k) with ha
  have hcov : ∑ k, ∑ l, v k * spinCov q k l * v l =
      ∑ σ, q σ * (a σ) ^ 2 - (∑ σ, q σ * a σ) ^ 2 := by
    rw [ha, sum_sq_expand, mean_sq_expand, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold spinCov covariance
    ring
  rw [hcov]
  have hMr : (M : ℝ) = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt (Nat.cast_nonneg M)).symm
  have e1 : ∀ σ, (a σ / Real.sqrt M - ∑ τ, q τ * (a τ / Real.sqrt M)) ^ 2 =
      ((a σ) ^ 2 - 2 * a σ * (∑ τ, q τ * a τ) + (∑ τ, q τ * a τ) ^ 2) / M := by
    intro σ
    have : ∑ τ, q τ * (a τ / Real.sqrt M) = (∑ τ, q τ * a τ) / Real.sqrt M := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun τ _ => ?_); ring
    rw [this, div_sub_div_same, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  simp only [show ∀ σ, (∑ k, v.ofLp k * spin (σ k)) = a σ from fun σ => rfl]
  simp only [e1]
  set E := ∑ τ, q τ * a τ with hE
  rw [show ∑ x, q x * ((a x ^ 2 - 2 * a x * E + E ^ 2) / (M : ℝ)) =
      (∑ x, q x * (a x ^ 2 - 2 * a x * E + E ^ 2)) / (M : ℝ) by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)]
  congr 1
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hq1]
  have e2 : ∑ σ, q σ * (2 * a σ * E) = 2 * E ^ 2 := by
    have : ∑ σ, q σ * (2 * a σ * E) = 2 * E * ∑ σ, q σ * a σ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun σ _ => ?_); ring
    rw [this, ← hE]; ring
  rw [e2]; ring
end Cov2

section Shift
variable {M : ℕ}
local notation "FieldT" => TFIMPhaseDiagram.Classical.Field

lemma specWeight_nonneg (K : CycleParameters M) (w : Fin M → FieldT) (s : Spins M) :
    0 ≤ specWeight K w s := by
  cases K with
  | ordinary k =>
    simp only [specWeight, cycleWeight]; split_ifs <;> positivity
  | parity a p =>
    simp only [specWeight, pathCycleWeight, cycleWeight, zeroCycleBase]
    split_ifs <;> positivity

lemma specLaw_prob (K : CycleParameters M) (w : Fin M → FieldT) (h : ValidCycle K w) :
    IsProbabilityMeasure (specLaw K w) := by
  constructor
  unfold specLaw finiteLaw specProb normalize
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => div_nonneg (specWeight_nonneg K w s)
    (Finset.sum_nonneg (fun y _ => specWeight_nonneg K w y))), ← Finset.sum_div, div_self h.2.ne',
    ENNReal.ofReal_one]

def shiftF (w : Fin M → FieldT) (c : Fin M → ℝ) : Fin M → FieldT :=
  fun k => match w k with
    | .finite a => .finite (a + c k)
    | .plus => .plus
    | .minus => .minus

def pinD (w : Fin M → FieldT) (c : Fin M → ℝ) : ℝ :=
  ∑ k, (match w k with | .finite _ => (0 : ℝ) | .plus => c k | .minus => -c k)

lemma compat_shift (w : Fin M → FieldT) (c : Fin M → ℝ) (s : Spins M) :
    compatible (shiftF w c) s ↔ compatible w s := by
  unfold compatible shiftF
  apply forall_congr'; intro k
  cases w k <;> simp

lemma field_shift (w : Fin M → FieldT) (c : Fin M → ℝ) (s : Spins M) (hc : compatible w s) :
    fieldEnergy (shiftF w c) s = fieldEnergy w s + ∑ k, c k * spin (s k) - pinD w c := by
  unfold fieldEnergy pinD shiftF
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hk := hc k
  cases h : w k with
  | finite a => simp only [h]; ring
  | plus =>
    simp only [h] at hk ⊢
    rw [hk]; simp [spin]
  | minus =>
    simp only [h] at hk ⊢
    rw [hk]; simp [spin]

lemma specWeight_shift (K : CycleParameters M) (w : Fin M → FieldT) (c : Fin M → ℝ) (s : Spins M) :
    specWeight K w s * Real.exp (∑ k, c k * spin (s k)) =
      Real.exp (pinD w c) * specWeight K (shiftF w c) s := by
  by_cases hc : compatible w s
  · have hc' : compatible (shiftF w c) s := (compat_shift w c s).2 hc
    have hf := field_shift w c s hc
    cases K with
    | ordinary k =>
      simp only [specWeight, cycleWeight, if_pos hc, if_pos hc', cycleEnergy, hf]
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    | parity a p =>
      simp only [specWeight, pathCycleWeight, cycleWeight, if_pos hc, if_pos hc', cycleEnergy, hf]
      split_ifs
      · rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]; congr 2; ring
      · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · have hc' : ¬ compatible (shiftF w c) s := fun h => hc ((compat_shift w c s).1 h)
    cases K with
    | ordinary k => simp [specWeight, cycleWeight, hc, hc']
    | parity a p => simp only [specWeight, pathCycleWeight, cycleWeight, hc, hc', if_false]; split_ifs <;> simp

lemma specWeight_compat (K : CycleParameters M) (w : Fin M → FieldT) (s : Spins M)
    (h : specWeight K w s ≠ 0) : compatible w s := by
  by_contra hc; apply h
  cases K with
  | ordinary k => simp [specWeight, cycleWeight, hc]
  | parity a p => simp only [specWeight, pathCycleWeight, cycleWeight, hc, if_false]; split_ifs <;> rfl

lemma normalize_smul (f : Spins M → ℝ) (c : ℝ) (hc : c ≠ 0) : normalize (fun s => c * f s) = normalize f := by
  funext x; unfold normalize; rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]

lemma exists_pos_weight (K : CycleParameters M) (w : Fin M → FieldT) (hv : ValidCycle K w) :
    ∃ s0, 0 < specWeight K w s0 := by
  by_contra h
  push_neg at h
  have := hv.2
  have : ∑ s, specWeight K w s ≤ 0 := Finset.sum_nonpos (fun s _ => h s)
  linarith

lemma tilt_spec (K : CycleParameters M) (w : Fin M → FieldT) (hv : ValidCycle K w) (c : Fin M → ℝ) :
    tilt (specLaw K w) (fun s => ∑ k, c k * spin (s k)) = specLaw K (shiftF w c) := by
  have hS : 0 < ∑ s, specWeight K w s := hv.2
  have hp : ∀ s, 0 ≤ specProb K w s := fun s => div_nonneg (specWeight_nonneg K w s) hS.le
  obtain ⟨s0, hs0⟩ := exists_pos_weight K w hv
  have hpos : 0 < ∑ s, specProb K w s * Real.exp (∑ k, c k * spin (s k)) :=
    Finset.sum_pos' (fun s _ => mul_nonneg (hp s) (Real.exp_pos _).le)
      ⟨s0, Finset.mem_univ _, mul_pos (div_pos hs0 hS) (Real.exp_pos _)⟩
  unfold specLaw
  rw [tilt_finiteLaw _ hp _ hpos]
  congr 1
  have e : (fun s => specProb K w s * Real.exp (∑ k, c k * spin (s k))) =
      fun s => (Real.exp (pinD w c) / ∑ s, specWeight K w s) * specWeight K (shiftF w c) s := by
    funext s; unfold specProb normalize
    rw [div_mul_eq_mul_div, specWeight_shift]; ring
  rw [e, normalize_smul _ _ (by positivity)]
  rfl

end Shift

section CovBound
variable {M : ℕ}

lemma tanh_pos' (x : ℝ) (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

lemma alpha_pos (hM : 0 < M) (η : ℝ) (hη : 0 < η) : 0 < alphaMesh M η := by
  unfold alphaMesh
  rw [if_neg hη.ne']
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  exact div_pos (tanh_pos' η hη) (mul_pos hMr (tanh_pos' _ (div_pos hη hMr)))

lemma fcov_bdd (p : Spins M → ℝ) :
    BddAbove {r | ∃ x : EuclideanSpace ℝ (Fin M), ‖x‖ = 1 ∧ r = ∑ i, ∑ j, x i * spinCov p i j * x j} := by
  refine ⟨∑ i, ∑ j, |spinCov p i j|, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  have hi := coord_le x i; have hj := coord_le x j
  rw [hx] at hi hj
  rw [abs_mul, abs_mul]
  calc |x i| * |spinCov p i j| * |x j| ≤ 1 * |spinCov p i j| * 1 := by gcongr
    _ = |spinCov p i j| := by ring

lemma abs_signed (M : ℕ) (hM : 0 < M) (a : ℝ) (ha : 0 < a) (p : Bool) (k : Fin M) :
    |signedCoupling a p k| = coupling M a := by
  unfold signedCoupling
  have := coupling_pos M hM a ha
  split_ifs
  · rw [abs_neg, abs_of_pos this]
  · rw [abs_of_pos this]

lemma cov_bound (hM : 0 < M) (hM3 : 3 ≤ M) (K : CycleParameters M) (w : Fin M → TFIMPhaseDiagram.Classical.Field)
    (hv : ValidCycle K w) (η : ℝ) (hη : 0 ≤ η) (hb : BoundedCycle η K) (u : EuclideanSpace ℝ (Fin M)) :
    sphereCovNorm (tilt ((specLaw K w).map (phi hM)) (fun x => dot u x.val)) ≤ alphaMesh M η := by
  have := specLaw_prob K w hv
  have hφ : Measurable (phi (M := M) hM) := measurable_of_finite _
  have htm := tilt_map (specLaw K w) (phi hM) hφ (fun x => dot u x.val) (dot_meas u)
  rcases hη.eq_or_lt with h0 | hpos
  · subst h0
    have ha : alphaMesh M 0 = 1 := by simp [alphaMesh]
    rw [ha]
    have : IsProbabilityMeasure ((specLaw K w).map (phi hM)) := Measure.isProbabilityMeasure_map hφ.aemeasurable
    have := tilt_prob ((specLaw K w).map (phi hM)) (fun x => dot u x.val) ‖u‖ (fun x => dot_bound u x)
    exact sphereCov_le_one _
  · set c : Fin M → ℝ := fun k => u k / Real.sqrt M with hc
    have hU : (fun x : Sphere M => dot u x.val) ∘ phi hM = fun s => ∑ k, c k * spin (s k) := by
      funext s
      simp only [Function.comp_apply, dot, phi, phiV_apply, hc]
      refine Finset.sum_congr rfl (fun k _ => ?_); ring
    rw [htm, hU, tilt_spec K w hv c]
    set w' := shiftF w c with hw'
    obtain ⟨s0, hs0⟩ := exists_pos_weight K w hv
    have hcomp0 : compatible w' s0 := (compat_shift w c s0).2 (specWeight_compat K w s0 hs0.ne')
    have hpos' : 0 < specWeight K w' s0 := by
      have e := specWeight_shift K w c s0
      have : 0 < specWeight K w s0 * Real.exp (∑ k, c k * spin (s0 k)) := mul_pos hs0 (Real.exp_pos _)
      rw [e] at this
      exact pos_of_mul_pos_right this (Real.exp_pos _).le
    have hS' : 0 < ∑ s, specWeight K w' s :=
      Finset.sum_pos' (fun s _ => specWeight_nonneg K w' s) ⟨s0, Finset.mem_univ _, hpos'⟩
    set q := specProb K w' with hq_def
    have hq : ∀ s, 0 ≤ q s := fun s => div_nonneg (specWeight_nonneg K w' s) hS'.le
    have hq1 : ∑ s, q s = 1 := by
      simp only [hq_def, specProb, normalize]; rw [← Finset.sum_div, div_self hS'.ne']
    have hα : finiteCovNorm q / M ≤ alphaMesh M η := by
      cases K with
      | ordinary k =>
        have hbk : ∀ j, |k j| ≤ coupling M η := by
          rcases hb with h | h
          · exact absurd h hpos.ne'
          · exact h
        exact lemma_14 M hM3 k w' ⟨s0, hcomp0⟩ (coupling M η) η (coupling_pos M hM η hpos) hpos hbk
          (tanh_coupling M hM η hpos)
      | parity a p =>
        have ha : η ≤ a := hb
        have ha0 : 0 < a := lt_of_lt_of_le hpos ha
        have hqe : q = cycleProb (signedCoupling a p) w' := by
          rw [hq_def]; unfold specProb cycleProb
          congr 1; funext s; simp [specWeight, pathCycleWeight, ha0.ne']
        have hbk : ∀ j, |signedCoupling a p j| ≤ coupling M η := fun j => by
          rw [abs_signed M hM a ha0 p j]; exact coupling_anti M hM η a hpos ha
        rw [hqe]
        exact lemma_14 M hM3 (signedCoupling a p) w' ⟨s0, hcomp0⟩ (coupling M η) η (coupling_pos M hM η hpos)
          hpos hbk (tanh_coupling M hM η hpos)
    unfold sphereCovNorm
    apply Real.sSup_le _ (alpha_pos hM η hpos).le
    rintro r ⟨v, hv1, rfl⟩
    show ∫ x, (dot v x.val - ∫ y, dot v y.val ∂((finiteLaw q).map (phi hM))) ^ 2 ∂((finiteLaw q).map (phi hM)) ≤ _
    rw [var_sphere hM q hq hq1 v]
    have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (∑ k, ∑ l, v k * spinCov q k l * v l) / M ≤ finiteCovNorm q / M :=
          div_le_div_of_nonneg_right (le_csSup (fcov_bdd q) ⟨v, hv1, rfl⟩) hMr
      _ ≤ _ := hα

end CovBound

section Final

lemma W_bound {n M : ℕ} (hM : 0 < M) (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → Spins M) :
    |cycleInteraction J s| ≤ (1 / 2) * ∑ i, ∑ j, |J i j| := by
  unfold cycleInteraction
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hk : ∀ i j, |∑ k, spin (s i k) * spin (s j k)| ≤ M := by
    intro i j
    calc |∑ k, spin (s i k) * spin (s j k)| ≤ ∑ k : Fin M, |spin (s i k) * spin (s j k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _k : Fin M, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          unfold spin; split_ifs <;> norm_num
      _ = M := by simp
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * M))]
  calc 1 / (2 * (M : ℝ)) * |∑ i, ∑ j, J i j * ∑ k, spin (s i k) * spin (s j k)|
      ≤ 1 / (2 * (M : ℝ)) * ∑ i, ∑ j, |J i j| * M := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk i j) (abs_nonneg _)
    _ = (1 / 2) * ∑ i, ∑ j, |J i j| := by
        rw [show (∑ i, ∑ j, |J i j| * (M : ℝ)) = (∑ i, ∑ j, |J i j|) * M by simp [Finset.sum_mul]]
        field_simp

lemma sphereV_meas {n M : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Measurable (sphereInteraction (N := M) J) := by
  have hx : ∀ i (k : Fin M), Measurable (fun x : Fin n → Sphere M => (x i).val k) :=
    fun i k => (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))
  unfold sphereInteraction dot
  refine Measurable.const_mul (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))) _
  exact (Finset.measurable_sum _ (fun k _ => (hx i k).mul (hx j k))).const_mul _

end Final

end TFIMPhaseDiagram.Classical.KL12

open TFIMPhaseDiagram.Classical KL12 in
theorem solution :
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      lam*spectralWidth J*alphaMesh M η < 1 →
      let μ := systemTilt K w J lam
      let C := 1/(1-lam*spectralWidth J*alphaMesh M η)
      ∀ (ρ : Measure (Fin n → Spins M)), IsProbabilityMeasure ρ → ρ ≪ μ →
        ∀ t : ℕ, klDiv (systemRun K w J lam ρ (t+1)) μ ≤
          ENNReal.ofReal (1-1/(C*n)) * klDiv (systemRun K w J lam ρ t) μ := by
  intro n M hn hM3 K w hval J hJ η hη hbd lam hl0 hl1 hsub μ C ρ hρ hac t
  have hM : 0 < M := by omega
  have hspec : ∀ i, IsProbabilityMeasure (specLaw (K i) (w i)) := fun i => specLaw_prob _ _ (hval i)
  set πs : Fin n → Measure (Spins M) := fun i => specLaw (K i) (w i) with hπs
  set V : (Fin n → Spins M) → ℝ := fun s => lam * cycleInteraction J s with hV
  have hφ : Measurable (phi (M := M) hM) := measurable_of_finite _
  have hΦ : Measurable (Phi (n := n) hM) := measurable_of_finite _
  set μt : Fin n → Measure (Sphere M) := fun i => (πs i).map (phi hM) with hμt
  have hμtp : ∀ i, IsProbabilityMeasure (μt i) := fun i => Measure.isProbabilityMeasure_map hφ.aemeasurable
  set Vt : (Fin n → Sphere M) → ℝ := sphereInteraction (Jt lam J) with hVt_def
  have hVt : Measurable Vt := sphereV_meas _
  set c : ℝ := -(lam * mJ J * n / 2) with hc
  have hVc : ∀ s, Vt (Phi hM s) = V s + c := by
    intro s; rw [hVt_def, sphere_Phi hM lam J s, hc, hV]; ring
  set B := (1 / 2) * ∑ i, ∑ j, |J i j| with hB_def
  have hB : ∀ s : Fin n → Spins M, |V s| ≤ B := by
    intro s
    rw [hV, abs_mul, abs_of_nonneg hl0]
    calc lam * |cycleInteraction J s| ≤ 1 * |cycleInteraction J s| :=
          mul_le_mul_of_nonneg_right hl1 (abs_nonneg _)
      _ ≤ B := by rw [one_mul]; exact W_bound hM J s
  have hVm : Measurable V := measurable_of_finite _
  have hpi : (Measure.pi πs).map (Phi hM) = Measure.pi μt :=
    Measure.pi_map_pi (fun i => hφ.aemeasurable)
  have hμ : μ = tilt (Measure.pi πs) V := rfl
  have hν : tilt (Measure.pi μt) Vt = μ.map (Phi hM) := by
    rw [← hpi, tilt_map _ _ hΦ _ hVt, hμ]
    congr 1
    have e : Vt ∘ Phi hM = fun s => V s + c := funext hVc
    rw [e, tilt_add_const]
  have hcov : ∀ i (u : EuclideanSpace ℝ (Fin M)),
      sphereCovNorm (tilt (μt i) (fun x => dot u x.val)) ≤ alphaMesh M η :=
    fun i u => cov_bound hM hM3 (K i) (w i) (hval i) η hη (hbd i) u
  have hopn : realOpNorm (Jt lam J) = lam * spectralWidth J := opNorm_Jt hn lam hl0 J
  have hsub' : realOpNorm (Jt lam J) * alphaMesh M η < 1 := by rw [hopn]; exact hsub
  have h13 := theorem_13 n M hn hM μt hμtp (Jt lam J) (Jt_psd hn lam hl0 J hJ) (alphaMesh M η) hcov hsub'
  obtain ⟨-, hcon⟩ := h13
  obtain ⟨hpr, hacr⟩ := run_ac hn πs V hVm B hB ρ hac t
  have hpr' : IsProbabilityMeasure (systemRun K w J lam ρ t) := hpr
  have hbase : IsProbabilityMeasure (systemBase K w) := by
    show IsProbabilityMeasure (Measure.pi πs); infer_instance
  have hξp : IsProbabilityMeasure ((systemRun K w J lam ρ t).map (Phi hM)) :=
    Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have hac' : (systemRun K w J lam ρ t).map (Phi hM) ≪ tilt (Measure.pi μt) Vt := by
    rw [hν]; exact hacr.map hΦ
  have key := hcon _ hξp hac'
  have hμp : IsProbabilityMeasure μ := tilt_prob _ V B hB
  have hG : glauberStep μt Vt ((systemRun K w J lam ρ t).map (Phi hM)) =
      (systemRun K w J lam ρ (t + 1)).map (Phi hM) :=
    glauber_map hM πs V Vt hVt c hVc (systemRun K w J lam ρ t)
  have hrp : IsProbabilityMeasure (systemRun K w J lam ρ (t + 1)) := (run_ac hn πs V hVm B hB ρ hac (t + 1)).1
  have hμp' : IsProbabilityMeasure (systemTilt K w J lam) := hμp
  rw [hG, hν, kl_map_eq _ _ (Phi hM) Psi hΦ Psi_meas (Psi_Phi hM),
    kl_map_eq _ _ (Phi hM) Psi hΦ Psi_meas (Psi_Phi hM), hopn] at key
  exact key
