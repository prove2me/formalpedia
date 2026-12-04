-- Prove2me | solution 1 for Kyprianou.Ch07.vigonCollapsedTailGapForcesIntegralDivergenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T07:51:47.735487+00:00
-- url     : https://prove2.me/submissions/9c2c17c7-74c5-4fe7-8387-5e92fa94ec61

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic
import Theorems.hex_29.hex_6e.Thm_strictTailReciprocalLIntegralEqTopOfInfiniteNearZeroMassV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (Pi : Measure ℝ)
    (hLevy : (∫⁻ t : ℝ, ENNReal.ofReal (min 1 (t^2)) ∂Pi) < ⊤)
    (hPositive : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) = ⊤)
    (hGap :
    ∃ (c K : NNReal), 0 < c ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      (c : ENNReal) ≤
        (∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) +
        ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) +
          (K : ENNReal)) /
        (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) e) ∂Pi)) :
    (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) = ⊤ := by
  classical
  obtain ⟨c, K, hc, hGap⟩ := hGap
  let B (t : ℝ) : ENNReal := ∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi
  let T (t : ℝ) : ENNReal := ENNReal.ofReal t
  let f (t : ℝ) : ENNReal := ENNReal.ofReal (t^2) / B t
  let rho : Measure ℝ := Pi.withDensity T
  let R : Measure ℝ := rho + (K : ENNReal) • Measure.dirac 1
  let G (t : ℝ) : ENNReal := R (Ioc t 1)
  let W : Measure ℝ := Pi.withDensity f
  let d : NNReal := c / 2
  have hd : 0 < (d : ENNReal) := by
    exact_mod_cast (show 0 < d from div_pos hc (by norm_num))
  have hdtop : (d : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hdSum : (d : ENNReal) + d = c := by
    exact_mod_cast (show d + d = c by dsimp [d]; ring)
  have hT : Measurable T := ENNReal.measurable_ofReal.comp measurable_id
  have hGmono : Antitone G := fun x y hxy =>
    measure_mono (fun _ h => ⟨hxy.trans_lt h.1, h.2⟩)
  have hGm : Measurable G := hGmono.measurable
  have hInv : Measurable (fun t : ℝ => (G t)⁻¹) := hGm.inv
  have hR (t : ℝ) (ht : t < 1) :
      G t = (∫⁻ x in Ioc t 1, T x ∂Pi) + (K : ENNReal) := by
    change (rho + (K : ENNReal) • Measure.dirac (1:ℝ) : Measure ℝ) (Ioc t 1) = _
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (show (1:ℝ) ∈ Ioc t 1 from ⟨ht, le_rfl⟩)]
    simp [rho, withDensity_apply _ measurableSet_Ioc]
  have hTailFin (t : ℝ) (ht : 0 < t) :
      (∫⁻ x in Ioc t 1, T x ∂Pi) < ⊤ := by
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (min 1 (x^2))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_id.pow_const 2))
    calc
      _ ≤ ∫⁻ x in Ioc t 1, ENNReal.ofReal (1/t) * ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        have hx0 : 0 ≤ x := (ht.trans hx.1).le
        have hs : x^2 ≤ 1 := by
          nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx.2)]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/t), min_eq_right hs]
        apply ENNReal.ofReal_le_ofReal
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀ ht).2 (by nlinarith [mul_le_mul_of_nonneg_left hx.1.le hx0])
      _ ≤ ∫⁻ x, ENNReal.ofReal (1/t) * ENNReal.ofReal (min 1 (x^2)) ∂Pi :=
        setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (1/t) * ∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂Pi :=
        lintegral_const_mul _ hm
      _ < ⊤ := ENNReal.mul_lt_top (by simp) hLevy
  have hGfin (t : ℝ) (ht : 0 < t) : G t ≠ ⊤ := by
    by_cases hlt : t < 1
    · rw [hR t hlt]
      exact (ENNReal.add_lt_top.mpr ⟨hTailFin t ht, by simp⟩).ne
    · simp [G, Ioc_eq_empty hlt]
  have hInf : R (Ioc 0 1) = ⊤ := by
    rw [show R (Ioc 0 1) = G 0 from rfl, hR 0 zero_lt_one]
    simp [T, hPositive]
  change (∫⁻ t in Ioc 0 1, f t ∂Pi) = ⊤
  by_contra hJ
  have hW (s : Set ℝ) (hs : MeasurableSet s) :
      W s = ∫⁻ t in s, f t ∂Pi := withDensity_apply _ hs
  have hWfin : W (Ioc 0 1) ≠ ⊤ := by rw [hW _ measurableSet_Ioc]; exact hJ
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have haPos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haOne (n : ℕ) : a n < 1 := by dsimp [a]; exact (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have haAnti : Antitone a := by
    intro n m hnm
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add (Nat.cast_le.mpr hnm) le_rfl)
  have haSmall (x : ℝ) (hx : 0 < x) : ∃ n, a n < x := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    refine ⟨n, ?_⟩
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith : (n:ℝ)+1 ≤ (n:ℝ)+2)).trans_lt hn
  let S (n : ℕ) := Ioc 0 (a n)
  have hs : Antitone S := fun _ _ hnm => fun _ hx => ⟨hx.1, hx.2.trans (haAnti hnm)⟩
  have hEmpty : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hmem (n : ℕ) : x ∈ S n := mem_iInter.mp hx n
    obtain ⟨n, hn⟩ := haSmall x (hmem 0).1
    exact (not_lt_of_ge (hmem n).2) hn
  have hInter := hs.measure_iInter
    (fun n => (measurableSet_Ioc : MeasurableSet (S n)).nullMeasurableSet)
    (μ := W) ⟨0, ne_top_of_le_ne_top hWfin
      (measure_mono (fun _ hx => ⟨hx.1, hx.2.trans (haOne 0).le⟩))⟩
  rw [hEmpty, measure_empty] at hInter
  obtain ⟨N, hN⟩ : ∃ n, W (S n) < (d : ENNReal) := by
    by_contra! hh
    have hh' := le_iInf hh
    rw [← hInter] at hh'
    exact hd.not_ge hh'
  let r := a N
  have hr : 0 < r := haPos N
  have hr1 : r < 1 := haOne N
  have hSmall (t : ℝ) (ht : t ≤ r) : (∫⁻ x in Ioc 0 t, f x ∂Pi) < (d : ENNReal) := by
    rw [← hW _ measurableSet_Ioc]
    exact (measure_mono (μ := W) (show Ioc 0 t ⊆ S N from fun _ hx => ⟨hx.1, hx.2.trans ht⟩)).trans_lt hN
  have hRatio (t : ℝ) (ht : t ∈ Ioc 0 r) : (d : ENNReal) ≤ T t * G t / B t := by
    have h := hGap t ht.1 (ht.2.trans hr1.le)
    change (c:ENNReal) ≤ (∫⁻ x in Ioc 0 t, f x ∂Pi) +
      T t * ((∫⁻ x in Ioc t 1, T x ∂Pi) + (K:ENNReal)) / B t at h
    rw [← hR t (ht.2.trans_lt hr1)] at h
    by_contra! hh
    apply (not_lt_of_ge h)
    rw [← hdSum]
    exact ENNReal.add_lt_add (hSmall t ht.2) hh
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 r) : (d : ENNReal) * (T t * (G t)⁻¹) ≤ f t := by
    have htT : 0 < T t := ENNReal.ofReal_pos.mpr ht.1
    by_cases hB : B t = 0
    · dsimp only [f]
      rw [hB, div_eq_mul_inv, ENNReal.inv_zero, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht.1 2))]
      exact le_top
    have hGzero : G t ≠ 0 := by
      intro hz
      have hh := hRatio t ht
      rw [hz, mul_zero, ENNReal.zero_div] at hh
      exact hd.not_ge hh
    calc
      _ ≤ (T t * G t / B t) * (T t * (G t)⁻¹) :=
        mul_le_mul' (hRatio t ht) le_rfl
      _ = T t * T t * (B t)⁻¹ * (G t * (G t)⁻¹) := by simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = f t := by
        rw [ENNReal.mul_inv_cancel hGzero (hGfin t ht.1), mul_one]
        simp [f, T, pow_two, ENNReal.ofReal_mul ht.1.le, div_eq_mul_inv]
  have hDiverge := strictTailReciprocalLIntegralEqTopOfInfiniteNearZeroMassV1 R 1 zero_lt_one hInf hGfin r hr
  change lintegral (R.restrict (Ioc 0 r)) (fun t => (G t)⁻¹) = ⊤ at hDiverge
  have hInt : lintegral (R.restrict (Ioc 0 r)) (fun t => (G t)⁻¹) =
      ∫⁻ t in Ioc 0 r, T t * ((G t)⁻¹) ∂Pi := by
    rw [← lintegral_indicator measurableSet_Ioc]
    change (∫⁻ t, (Ioc 0 r).indicator (fun t => (G t)⁻¹) t ∂(rho + (K : ENNReal) • Measure.dirac 1)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    have hn : (1:ℝ) ∉ Ioc 0 r := fun hh => hr1.not_ge hh.2
    rw [Set.indicator_of_notMem hn]
    simp only [smul_zero, add_zero]
    change (∫⁻ t, (Ioc 0 r).indicator (fun t => (G t)⁻¹) t ∂Pi.withDensity T) = _
    have hInd : Measurable ((Ioc 0 r).indicator (fun t : ℝ => (G t)⁻¹)) := hInv.indicator measurableSet_Ioc
    rw [lintegral_withDensity_eq_lintegral_mul Pi hT hInd]
    rw [← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases hmem : t ∈ Ioc 0 r <;> simp [hmem, Set.indicator]
  rw [hInt] at hDiverge
  have hL : (d : ENNReal) * (∫⁻ t in Ioc 0 r, T t * ((G t)⁻¹) ∂Pi) ≤
      ∫⁻ t in Ioc 0 r, f t ∂Pi := by
    have hm : Measurable (fun t : ℝ => T t * (G t)⁻¹) := hT.mul hInv
    rw [← lintegral_const_mul (μ := Pi.restrict (Ioc 0 r)) (d:ENNReal) hm]
    exact setLIntegral_mono' measurableSet_Ioc hPoint
  rw [hDiverge, ENNReal.mul_top hd.ne'] at hL
  have hWtop : W (Ioc 0 r) = ⊤ := by
    rw [hW _ measurableSet_Ioc]
    exact top_unique hL
  apply hWfin
  apply top_unique
  rw [← hWtop]
  exact measure_mono (fun _ ht => ⟨ht.1, ht.2.trans hr1.le⟩)
