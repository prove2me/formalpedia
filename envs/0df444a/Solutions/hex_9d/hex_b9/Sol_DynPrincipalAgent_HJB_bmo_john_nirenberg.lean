-- Prove2me | solution 1 for DynPrincipalAgent.HJB.bmo_john_nirenberg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:52:24.686165+00:00
-- url     : https://prove2.me/submissions/f3cb753d-cd27-4d45-b861-07812c270fb6

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology intervalIntegral
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace Energy

/-- `(∫_s^T f)^{n+1} = (n+1) ∫_s^T f(r) (∫_r^T f)^n dr` for integrable `f`. -/
lemma pow_int_eq (f : ℝ → ℝ) (s T : ℝ) (hf : IntervalIntegrable f volume s T) (n : ℕ) :
    (∫ r in s..T, f r) ^ (n + 1) = (n + 1) * ∫ r in s..T, f r * (∫ u in r..T, f u) ^ n := by
  set H : ℝ → ℝ := fun x => ∫ v in s..x, f v with hHdef
  have hH : AbsolutelyContinuousOnInterval H s T :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  set C := H T with hC
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) s T :=
    (LipschitzWith.const (α := ℝ) C).lipschitzOnWith.absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval (fun x => C - H x) s T := hc.sub hH
  have hG : ∀ k : ℕ, AbsolutelyContinuousOnInterval (fun x => (C - H x) ^ k) s T := by
    intro k
    induction k with
    | zero => simpa using (LipschitzWith.const (α := ℝ) (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    | succ k ih => simpa [pow_succ] using ih.fun_mul hF
  have key := (hG (n + 1)).integral_deriv_eq_sub
  have hd : ∀ᵐ x, x ∈ uIoc s T → deriv (fun x => (C - H x) ^ (n + 1)) x =
      -((n + 1) * (f x * (C - H x) ^ n)) := by
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxm
    have : HasDerivAt (fun x => (C - H x) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (C - H x) ^ (n + 1 - 1) * (0 - f x)) x :=
      ((hasDerivAt_const x C).sub (hx (uIoc_subset_uIcc hxm) s (by simp))).pow (n + 1)
    rw [this.deriv]
    push_cast
    ring
  rw [intervalIntegral.integral_congr_ae hd, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at key
  have hCH : ∀ x ∈ uIcc s T, C - H x = ∫ u in x..T, f u := by
    intro x hx
    simp only [hC, hHdef]
    exact intervalIntegral.integral_interval_sub_left hf (hf.mono_set (uIcc_subset_uIcc_left hx))
  have hint : ∫ r in s..T, f r * (C - H r) ^ n = ∫ r in s..T, f r * (∫ u in r..T, f u) ^ n :=
    intervalIntegral.integral_congr fun x hx => by simp only [hCH x hx]
  have hs : C - H s = ∫ u in s..T, f u := hCH s (by simp)
  rw [← hC, sub_self, zero_pow (by omega), zero_sub, hs, hint] at key
  linarith

lemma lint_Icc_eq {h : ℝ → ℝ≥0∞} (hm : Measurable h) {s T : ℝ} (hfin : ∫⁻ r in Icc s T, h r ≠ ⊤)
    {a b : ℝ} (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫⁻ r in Icc a b, h r = ENNReal.ofReal (∫ r in a..b, (h r).toReal) := by
  have hfin' : ∫⁻ r in Icc a b, h r ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set (Icc_subset_Icc ha hb))
  have hlt : ∀ᵐ r ∂(volume.restrict (Icc a b)), h r < ⊤ := ae_lt_top hm hfin'
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin')
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  refine lintegral_congr_ae ?_
  filter_upwards [hlt] with r hr
  exact (ENNReal.ofReal_toReal hr.ne).symm

/-- The identity `(∫_s^T h)^{n+1} = (n+1) ∫_s^T h(r) (∫_r^T h)^n dr` for lower integrals. -/
lemma pow_lint_eq {h : ℝ → ℝ≥0∞} (hm : Measurable h) {s T : ℝ} (hsT : s ≤ T)
    (hfin : ∫⁻ r in Icc s T, h r ≠ ⊤) (n : ℕ) :
    (∫⁻ r in Icc s T, h r) ^ (n + 1) =
      (n + 1) * ∫⁻ r in Icc s T, h r * (∫⁻ u in Icc r T, h u) ^ n := by
  set f : ℝ → ℝ := fun r => (h r).toReal with hfdef
  have hfi : IntegrableOn f (Icc s T) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hfii : IntervalIntegrable f volume s T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsT).2 hfi
  have hF : ContinuousOn (fun x => ∫ u in x..T, f u) (Icc s T) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := s) (b := T)
      (f := f) (by rwa [uIcc_of_le hsT])
    rwa [uIcc_of_le hsT] at this
  have hg : IntegrableOn (fun r => f r * (∫ u in r..T, f u) ^ n) (Icc s T) :=
    hfi.mul_continuousOn (hF.pow n) isCompact_Icc
  have hlt : ∀ᵐ r ∂(volume.restrict (Icc s T)), h r < ⊤ := ae_lt_top hm hfin
  have hR : ∫⁻ r in Icc s T, h r * (∫⁻ u in Icc r T, h u) ^ n =
      ENNReal.ofReal (∫ r in s..T, f r * (∫ u in r..T, f u) ^ n) := by
    rw [intervalIntegral.integral_of_le hsT, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hg]
    · refine lintegral_congr_ae ?_
      filter_upwards [hlt, ae_restrict_mem measurableSet_Icc] with r hr hrI
      rw [lint_Icc_eq hm hfin hrI.1 hrI.2 le_rfl, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_pow (intervalIntegral.integral_nonneg hrI.2 fun _ _ => ENNReal.toReal_nonneg),
        ENNReal.ofReal_toReal hr.ne]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hrI
      exact mul_nonneg ENNReal.toReal_nonneg
        (pow_nonneg (intervalIntegral.integral_nonneg hrI.2 fun _ _ => ENNReal.toReal_nonneg) _)
  rw [lint_Icc_eq hm hfin le_rfl hsT le_rfl,
    ← ENNReal.ofReal_pow (intervalIntegral.integral_nonneg hsT fun _ _ => ENNReal.toReal_nonneg),
    pow_int_eq f s T hfii n, hR, ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  push_cast; rfl

section Prob

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

/-- A bound on `∫_A Y` for all `A ∈ m` gives the same bound against every `m`-measurable weight. -/
lemma mult_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {c : ℝ≥0∞}
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P ≤ c * ∫⁻ ω, g ω ∂P := by
  have hle : (P.withDensity Y).trim hm ≤ (c • P).trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      Measure.smul_apply, smul_eq_mul]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ ≤ ∫⁻ ω, g ω ∂((c • P).trim hm) := lintegral_mono' hle le_rfl
    _ = ∫⁻ ω, g ω ∂(c • P) := lintegral_trim hm hg
    _ = c * ∫⁻ ω, g ω ∂P := lintegral_smul_measure c g

/-- The squared integrand, frozen after `T` so that it is jointly measurable. -/
noncomputable def hh (β : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ‖β (min r.toNNReal T) ω‖ₑ ^ 2

/-- The remaining energy `∫_r^T |β_u|² du`. -/
noncomputable def XX (β : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ u in Icc r T, hh β T u ω

variable {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ≥0 → Ω → ℝ}

lemma hh_meas (hβ : IsStronglyProgressive 𝓕 β) (T : ℝ≥0) :
    Measurable (fun p : ℝ × Ω => hh β T p.1 p.2) :=
  (prog_joint hβ T).measurable.enorm.pow_const 2

lemma XX_meas (hβ : IsStronglyProgressive 𝓕 β) (T : ℝ≥0) :
    Measurable (fun p : ℝ × Ω => XX β T p.1 p.2) := by
  set S : Set ((ℝ × Ω) × ℝ) := {q | q.1.1 ≤ q.2 ∧ q.2 ≤ T} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hc : Measurable (fun q : (ℝ × Ω) × ℝ => hh β T q.2 q.1.2) :=
    (hh_meas hβ T).comp (f := fun q : (ℝ × Ω) × ℝ => (q.2, q.1.2))
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hm := (hc.indicator hS).lintegral_prod_right' (ν := volume)
  have heq : ∀ p : ℝ × Ω, XX β T p.1 p.2 =
      ∫⁻ u, S.indicator (fun q : (ℝ × Ω) × ℝ => hh β T q.2 q.1.2) (p, u) := by
    intro p
    rw [XX, ← lintegral_indicator measurableSet_Icc]
    rfl
  rw [show (fun p : ℝ × Ω => XX β T p.1 p.2) = _ from funext heq]
  exact hm

lemma hh_adapted (hβ : IsStronglyProgressive 𝓕 β) (T : ℝ≥0) {r : ℝ} (hr : r ≤ T) :
    Measurable[𝓕 r.toNNReal] (hh β T r) := by
  have : hh β T r = fun ω => ‖β r.toNNReal ω‖ₑ ^ 2 := by
    funext ω; simp only [hh, min_toNNReal hr]
  rw [this]
  exact (measurable_enorm.pow_const 2).comp (hβ.stronglyAdapted r.toNNReal).measurable

lemma pow_XX (hβ : IsStronglyProgressive 𝓕 β) (T : ℝ≥0) {s : ℝ} (hsT : s ≤ T) (ω : Ω)
    (hfin : XX β T s ω ≠ ⊤) (n : ℕ) :
    XX β T s ω ^ (n + 1) = (n + 1) * ∫⁻ r in Icc s T, hh β T r ω * XX β T r ω ^ n := by
  unfold XX
  exact pow_lint_eq (h := fun u => hh β T u ω)
    (Measurable.of_uncurry_right (f := fun r ω => hh β T r ω) (hh_meas hβ T)) hsT hfin n

/-- Conditional energy moments of a BMO integrand: if `E[1_A ∫_s^T |β|²] ≤ K P(A)` for `A ∈ 𝓕_s`,
then `E[g (∫_s^T |β|²)^n] ≤ n! K^n E[g]` for every nonnegative `𝓕_s`-measurable `g`. -/
theorem moment {P : Measure Ω} (hβ : IsStronglyProgressive 𝓕 β) {t T : ℝ≥0} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) [IsFiniteMeasure P]
    (hbmo : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, XX β T s ω ∂P ≤ K * P A) (n : ℕ) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ g : Ω → ℝ≥0∞, Measurable[𝓕 s] g →
      ∫⁻ ω, g ω * XX β T s ω ^ n ∂P ≤ n.factorial * K ^ n * ∫⁻ ω, g ω ∂P := by
  have hXm : ∀ r : ℝ, Measurable (XX β T r) := fun r =>
    Measurable.of_uncurry_left (f := fun r ω => XX β T r ω) (XX_meas hβ T)
  have h1 : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ g : Ω → ℝ≥0∞, Measurable[𝓕 s] g →
      ∫⁻ ω, g ω * XX β T s ω ∂P ≤ K * ∫⁻ ω, g ω ∂P :=
    fun s hts hsT g hg => mult_of_set (hXm s) (𝓕.le s) (hbmo s hts hsT) hg
  induction n with
  | zero => intro s _ _ g _; simp
  | succ n ih =>
    intro s hts hsT g hg
    have hgm : Measurable g := hg.mono (𝓕.le s) le_rfl
    -- the energy is a.s. finite
    have hfin : ∀ᵐ ω ∂P, XX β T s ω < ⊤ := by
      refine ae_lt_top (hXm s) ?_
      have := h1 s hts hsT (fun _ => 1) measurable_const
      simp only [one_mul, lintegral_const] at this
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (measure_ne_top _ _)) this
    have hsT' : (s : ℝ) ≤ T := by exact_mod_cast hsT
    have hjoint : Measurable (fun p : Ω × ℝ => g p.1 * (hh β T p.2 p.1 * XX β T p.2 p.1 ^ n)) :=
      (hgm.comp measurable_fst).mul (((hh_meas hβ T).comp measurable_swap).mul
        (((XX_meas hβ T).comp measurable_swap).pow_const n))
    have hr_meas : ∀ ω, Measurable (fun r => hh β T r ω * XX β T r ω ^ n) := fun ω =>
      (Measurable.of_uncurry_right (f := fun r ω => hh β T r ω) (hh_meas hβ T)).mul
        ((Measurable.of_uncurry_right (f := fun r ω => XX β T r ω) (XX_meas hβ T)).pow_const n)
    calc ∫⁻ ω, g ω * XX β T s ω ^ (n + 1) ∂P
        = ∫⁻ ω, (n + 1) * ∫⁻ r in Icc (s : ℝ) T, g ω * (hh β T r ω * XX β T r ω ^ n) ∂volume ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfin] with ω hω
          rw [pow_XX hβ T hsT' ω hω.ne n, lintegral_const_mul (g ω) (hr_meas ω), mul_left_comm]
      _ = (n + 1) * ∫⁻ r in Icc (s : ℝ) T, ∫⁻ ω, g ω * (hh β T r ω * XX β T r ω ^ n) ∂P := by
          rw [lintegral_const_mul' _ _ (by simp)]
          congr 1
          exact lintegral_lintegral_swap (f := fun ω r => g ω * (hh β T r ω * XX β T r ω ^ n))
            hjoint.aemeasurable
      _ ≤ (n + 1) * ∫⁻ r in Icc (s : ℝ) T, n.factorial * K ^ n * ∫⁻ ω, g ω * hh β T r ω ∂P := by
          refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc fun r hr => ?_)
          have hr0 : 0 ≤ r := le_trans s.2 hr.1
          have hsr : s ≤ r.toNNReal := Real.le_toNNReal_iff_coe_le hr0 |>.2 hr.1
          have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
          have hgr : Measurable[𝓕 r.toNNReal] (fun ω => g ω * hh β T r ω) :=
            (hg.mono (𝓕.mono hsr) le_rfl).mul (hh_adapted hβ T hr.2)
          have := ih r.toNNReal (le_trans hts hsr) hrT _ hgr
          rw [Real.coe_toNNReal r hr0] at this
          simpa only [mul_assoc] using this
      _ = (n + 1) * (n.factorial * K ^ n * ∫⁻ ω, g ω * XX β T s ω ∂P) := by
          rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_ne_top, ENNReal.pow_ne_top hK])]
          congr 2
          rw [lintegral_lintegral_swap (f := fun r ω => g ω * hh β T r ω) (((hgm.comp measurable_snd).mul
            (hh_meas hβ T)).aemeasurable)]
          refine lintegral_congr fun ω => ?_
          exact lintegral_const_mul (g ω) (f := fun u => hh β T u ω)
            (Measurable.of_uncurry_right (f := fun r ω => hh β T r ω) (hh_meas hβ T))
      _ ≤ (n + 1) * (n.factorial * K ^ n * (K * ∫⁻ ω, g ω ∂P)) := by
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (h1 s hts hsT g hg))
      _ = (n + 1).factorial * K ^ (n + 1) * ∫⁻ ω, g ω ∂P := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; ring

lemma XX_eq (T : ℝ≥0) (s : ℝ) (ω : Ω) :
    XX β T s ω = ∫⁻ r in Icc s T, ‖β r.toNNReal ω‖ₑ ^ 2 :=
  setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [hh, min_toNNReal hr.2]

theorem bmo_moments {P : Measure Ω} [IsFiniteMeasure P] (hβ : IsStronglyProgressive 𝓕 β)
    (t T : ℝ≥0) (K : ℝ)
    (hK : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A)
    (n : ℕ) (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, (∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume) ^ n ∂P
      ≤ n.factorial * ENNReal.ofReal K ^ n * P A := by
  have hbmo : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, XX β T s ω ∂P ≤ ENNReal.ofReal K * P A := by
    intro s hts hsT A hA
    simp only [XX_eq]
    exact hK s hts hsT A hA
  have hg : Measurable[𝓕 s] (A.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hA
  have := moment hβ ENNReal.ofReal_ne_top hbmo n s hts hsT _ hg
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  simp only [XX_eq] at this
  rw [← lintegral_indicator hA']
  convert this using 1
  · congr 1; funext ω
    by_cases h : ω ∈ A <;> simp [indicator, h]
  · rw [lintegral_indicator hA', setLIntegral_const, one_mul]

lemma exp_le_tsum (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (ε * x.toReal)) ≤
      ∑' n : ℕ, ENNReal.ofReal ε ^ n * x ^ n / n.factorial := by
  by_cases hx : x = ⊤
  · subst hx
    simp only [ENNReal.toReal_top, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    simp
  · have hxr : 0 ≤ ε * x.toReal := mul_nonneg hε ENNReal.toReal_nonneg
    rw [congr_fun Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial _)]
    refine le_of_eq (tsum_congr fun n => ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hxr, ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul hε, ENNReal.ofReal_toReal hx, mul_pow]

/-- The John–Nirenberg (energy) inequality for BMO integrands. -/
theorem bmo_jn {P : Measure Ω} [IsFiniteMeasure P] (hβ : IsStronglyProgressive 𝓕 β)
    (t T : ℝ≥0) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A)
    (ε : ℝ) (hε : 0 ≤ ε) (hεK : ε * K < 1)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (ε * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂P
      ≤ ENNReal.ofReal (1 - ε * K)⁻¹ * P A := by
  set X : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 with hXdef
  have hXm : Measurable X := by
    have : X = fun ω => XX β T s ω := funext fun ω => (XX_eq T s ω).symm
    rw [this]
    exact Measurable.of_uncurry_left (f := fun r ω => XX β T r ω) (XX_meas hβ T)
  have hint : ∀ ω, ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2 = (X ω).toReal := by
    intro ω
    have hm : AEStronglyMeasurable (fun r : ℝ => (β r.toNNReal ω) ^ 2)
        (volume.restrict (Icc (s : ℝ) T)) := by
      have h0 : Measurable (fun r : ℝ => (β (min r.toNNReal T) ω) ^ 2) :=
        (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => β (min r.toNNReal T) ω)
          (prog_joint hβ T).measurable).pow_const 2
      refine h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => ?_))
      simp only [min_toNNReal hr.2]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => sq_nonneg _) hm]
    congr 1
    refine lintegral_congr fun r => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (ε * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂P
      ≤ ∫⁻ ω in A, ∑' n : ℕ, ENNReal.ofReal ε ^ n * X ω ^ n / n.factorial ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [hint ω]
        exact exp_le_tsum ε hε (X ω)
    _ = ∑' n : ℕ, ENNReal.ofReal ε ^ n / n.factorial * ∫⁻ ω in A, X ω ^ n ∂P := by
        rw [lintegral_tsum fun n => ((hXm.pow_const n).const_mul _).div_const _ |>.aemeasurable]
        refine tsum_congr fun n => ?_
        simp_rw [div_eq_mul_inv]
        rw [← lintegral_const_mul _ (hXm.pow_const n)]
        refine lintegral_congr fun ω => ?_
        ring
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal ε * ENNReal.ofReal K) ^ n * P A := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hmom := bmo_moments hβ t T K hK n s hts hsT A hA
        calc ENNReal.ofReal ε ^ n / n.factorial * ∫⁻ ω in A, X ω ^ n ∂P
            ≤ ENNReal.ofReal ε ^ n / n.factorial * (n.factorial * ENNReal.ofReal K ^ n * P A) := by
              gcongr
          _ = (ENNReal.ofReal ε * ENNReal.ofReal K) ^ n * P A := by
              rw [ENNReal.div_eq_inv_mul, mul_pow]
              have hf : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
              have hf' : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
              calc (↑n.factorial)⁻¹ * ENNReal.ofReal ε ^ n * (↑n.factorial * ENNReal.ofReal K ^ n * P A)
                  = ((↑n.factorial)⁻¹ * ↑n.factorial) * (ENNReal.ofReal ε ^ n * ENNReal.ofReal K ^ n * P A) := by ring
                _ = ENNReal.ofReal ε ^ n * ENNReal.ofReal K ^ n * P A := by
                    rw [ENNReal.inv_mul_cancel hf hf', one_mul]
    _ = ENNReal.ofReal (1 - ε * K)⁻¹ * P A := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_mul hε,
          ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (mul_nonneg hε hK0)]

end Prob

end Energy
end DynPrincipalAgent.HJB

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (β : ℝ≥0 → Ω → ℝ) (hβ : IsStronglyProgressive 𝓕 β)
    (t T : ℝ≥0) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A)
    (ε : ℝ) (hε : 0 ≤ ε) (hεK : ε * K < 1)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (ε * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂P
      ≤ ENNReal.ofReal (1 - ε * K)⁻¹ * P A :=
  DynPrincipalAgent.HJB.Energy.bmo_jn hβ t T K hK0 hK ε hε hεK s hts hsT A hA
