-- Prove2me | solution 1 for Kyprianou.Ch07.twoPassVigonZeroDriftCollapsedGapV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T08:43:18.618398+00:00
-- url     : https://prove2.me/submissions/b9ca5c58-7642-4d25-b7e3-46224233fb51

import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Pi PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ) (c C K : NNReal)
    (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (hc : 0 < c) (hC : 0 < C)
    (hData :
      Measurable Aminus ∧ 0 < Aplus 1 ∧
      (∀ z : ℝ, z ∈ Ioc 0 1 → 0 < Aplus z ∧ Aplus z ≤ Aplus 1) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e → 0 < Aminus t) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e →
        (c : ENNReal) * (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)
          ≤ ENNReal.ofReal (Aminus t)) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e →
        (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ≤
          (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg)) ∧
      ENNReal.ofReal (Aplus 1) ≤ (C : ENNReal) *
        ((∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2 / Aminus t) ∂Pi) +
          ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal)) / ENNReal.ofReal (Aminus e))) :
    ((c / C : NNReal) : ENNReal) ≤
        (∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) +
        ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal)) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) e) ∂Pi) := by
  classical
  obtain ⟨hm, hMpos, hAplus, hAminus, hDown, hB, hUp⟩ := hData
  let B (t : ℝ) : ENNReal := ∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi
  let M := Aplus 1
  let m := ENNReal.ofReal M
  let a (t : ℝ) := ENNReal.ofReal (Aminus t)
  let k := ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal))
  have hmpos : 0 < m := ENNReal.ofReal_pos.mpr hMpos
  have hmne : m ≠ 0 := hmpos.ne'
  have hmfin : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcne : (c : ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
  have hCne : (C : ENNReal) ≠ 0 := by exact_mod_cast hC.ne'
  have hBmono : Monotone B := by
    intro t u htu
    apply setLIntegral_mono' measurableSet_Ico
    intro z hz
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (min_le_min_left _ htu) (neg_nonneg.mpr hz.2.le))
  let f (t : ℝ) : ENNReal := ENNReal.ofReal (t^2 / Aminus t)
  let g (t : ℝ) : ENNReal := ENNReal.ofReal (t^2) / B t
  have hf : Measurable f := ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).div hm)
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).div hBmono.measurable
  have hProd (t : ℝ) (ht : t ∈ Ioc 0 e) :
      (c : ENNReal) * B t ≤ m * a t := by
    have hsmall : m⁻¹ * (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) ≤
        ∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg := by
      rw [← lintegral_const_mul _ (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal (z * min t z)))]
      apply setLIntegral_mono' measurableSet_Ioc
      intro z hz
      have hAz := hAplus z hz
      have hn : 0 ≤ z * min t z := mul_nonneg hz.1.le (le_min ht.1.le hz.1.le)
      calc
        _ = ENNReal.ofReal (z * min t z / M) := by
          rw [ENNReal.ofReal_div_of_pos hMpos, div_eq_mul_inv]
          exact mul_comm _ _
        _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hn hAz.1 hAz.2)
    have hh : (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) ≤
        m * ∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg := by
      have h := mul_le_mul' (le_refl m) hsmall
      simpa only [← mul_assoc, ENNReal.mul_inv_cancel hmne hmfin, one_mul] using h
    calc
      _ ≤ (c:ENNReal) * (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) :=
        mul_le_mul' le_rfl (hB t ht)
      _ ≤ (c:ENNReal) * (m * ∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg) :=
        mul_le_mul' le_rfl hh
      _ = m * ((c:ENNReal) * ∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (hDown t ht)
  have hRatio (t : ℝ) (ht : t ∈ Ioc 0 e) : (c:ENNReal) * (a t)⁻¹ ≤ m * (B t)⁻¹ := by
    have ha : a t ≠ 0 := (ENNReal.ofReal_pos.mpr (hAminus t ht)).ne'
    have haf : a t ≠ ⊤ := ENNReal.ofReal_ne_top
    by_cases hz : B t = 0
    · rw [hz, ENNReal.inv_zero, ENNReal.mul_top hmne]
      exact le_top
    have hbf : B t ≠ ⊤ := by
      intro htop
      have hh := hProd t ht
      rw [htop, ENNReal.mul_top hcne] at hh
      exact (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hmfin) (lt_top_iff_ne_top.mpr haf)).ne (top_unique hh)
    have hmul := mul_le_mul' (hProd t ht) (le_refl ((a t)⁻¹ * (B t)⁻¹))
    calc
      _ = ((c:ENNReal) * B t) * ((a t)⁻¹ * (B t)⁻¹) := by
        calc
          _ = ((c:ENNReal) * (a t)⁻¹) * 1 := by rw [mul_one]
          _ = ((c:ENNReal) * (a t)⁻¹) * (B t * (B t)⁻¹) := by rw [ENNReal.mul_inv_cancel hz hbf]
          _ = _ := by ac_rfl
      _ ≤ (m * a t) * ((a t)⁻¹ * (B t)⁻¹) := hmul
      _ = _ := by
        calc
          _ = (m * (B t)⁻¹) * (a t * (a t)⁻¹) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel ha haf, mul_one]
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 e) : (c:ENNReal) * f t ≤ m * g t := by
    dsimp only [f, g]
    rw [ENNReal.ofReal_div_of_pos (hAminus t ht)]
    simp only [div_eq_mul_inv]
    calc
      _ = ENNReal.ofReal (t^2) * ((c:ENNReal) * (ENNReal.ofReal (Aminus t))⁻¹) := by ac_rfl
      _ ≤ ENNReal.ofReal (t^2) * (m * (B t)⁻¹) := mul_le_mul' le_rfl (hRatio t ht)
      _ = _ := by ac_rfl
  have hInt : (c:ENNReal) * (∫⁻ t in Ioc 0 e, f t ∂Pi) ≤
      m * (∫⁻ t in Ioc 0 e, g t ∂Pi) := by
    rw [← lintegral_const_mul _ hf, ← lintegral_const_mul _ hg]
    exact setLIntegral_mono' measurableSet_Ioc hPoint
  have hAtom : (c:ENNReal) * (k / a e) ≤ m * (k / B e) := by
    simp only [div_eq_mul_inv]
    calc
      _ = k * ((c:ENNReal) * (a e)⁻¹) := by ac_rfl
      _ ≤ k * (m * (B e)⁻¹) := mul_le_mul' le_rfl (hRatio e ⟨he,le_rfl⟩)
      _ = _ := by ac_rfl
  let I := (∫⁻ t in Ioc 0 e, f t ∂Pi) + k / a e
  let J := (∫⁻ t in Ioc 0 e, g t ∂Pi) + k / B e
  have hIJ : (c:ENNReal) * I ≤ m * J := by
    dsimp only [I,J]
    rw [mul_add, mul_add]
    exact add_le_add hInt hAtom
  have hUp' : m ≤ (C:ENNReal) * I := hUp
  have hCancel : (c:ENNReal) ≤ (C:ENNReal) * J := by
    have hh : m * (c:ENNReal) ≤ m * ((C:ENNReal) * J) := calc
      _ ≤ ((C:ENNReal) * I) * (c:ENNReal) := mul_le_mul' hUp' le_rfl
      _ = (C:ENNReal) * ((c:ENNReal) * I) := by ac_rfl
      _ ≤ (C:ENNReal) * (m * J) := mul_le_mul' le_rfl hIJ
      _ = _ := by ac_rfl
    have hh' := mul_le_mul' (le_refl m⁻¹) hh
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hmne hmfin, one_mul] using hh'
  have hh := mul_le_mul' (le_refl ((C:ENNReal)⁻¹)) hCancel
  rw [← mul_assoc, ENNReal.inv_mul_cancel hCne ENNReal.coe_ne_top, one_mul] at hh
  change ((c / C : NNReal) : ENNReal) ≤ J
  rw [ENNReal.coe_div hC.ne', div_eq_mul_inv, mul_comm]
  exact hh
