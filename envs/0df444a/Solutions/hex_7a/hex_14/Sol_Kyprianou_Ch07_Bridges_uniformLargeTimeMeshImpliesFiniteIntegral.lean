-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.uniformLargeTimeMeshImpliesFiniteIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:34:47.788074+00:00
-- url     : https://prove2.me/submissions/89f2603f-fe74-402c-8771-b7ed6e2776af

import Theorems.hex_1d.hex_cb.Thm_Kyprianou_Ch06_spitzerMeshAveragingKernelBounds
import Theorems.hex_a3.hex_34.Thm_Kyprianou_Ch06_spitzerMeshAverageIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution (f : Real → ENNReal) (hf : Measurable f) (hf1 : ∀ t, f t ≤ 1)
    (a : Real) (ha : 1 < a) (C : ENNReal) (hC : C < ⊤)
    (hBound : ∀ h ∈ Icc a (2*a), (∑' n : Nat,
      ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)) ≤ C) :
    (∫⁻ t in Ioi (1:Real), ENNReal.ofReal (1/t)*f t) < ⊤ := by
  let F (h : Real) := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)
  let K (t : Real) := ∑' n : Nat, if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
    then ENNReal.ofReal (1/(n+1:Real)^2) else 0
  let g (t : Real) := ENNReal.ofReal (1/t)*f t
  have ha0 : 0<a := by linarith
  have hAvg : (∫⁻ h in Icc a (2*a), F h) = ∫⁻ t, K t*f t :=
    Kyprianou.Ch06.spitzerMeshAverageIdentity f hf a ha0
  have hLower : ENNReal.ofReal (a/2)*(∫⁻ t in Ici (2*a), g t) ≤
      ∫⁻ h in Icc a (2*a), F h := by
    rw [hAvg,← lintegral_indicator measurableSet_Ici]
    have hM : Measurable g := ((measurable_const.div measurable_id).ennreal_ofReal.mul hf)
    rw [← lintegral_const_mul _ (hM.indicator measurableSet_Ici)]
    apply lintegral_mono
    intro t
    dsimp only [g]
    by_cases ht : 2*a≤t
    · rw [Set.indicator_of_mem (show t∈Ici (2*a) from ht),← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : 0≤a/2)]
      have hp : 0<t := (by positivity : 0<2*a).trans_le ht
      apply mul_le_mul_left
      rw [show a/2*(1/t)=a/(2*t) by ring]
      exact (Kyprianou.Ch06.spitzerMeshAveragingKernelBounds a t ha0 hp).2 ht
    · rw [Set.indicator_of_notMem (show t∉Ici (2*a) from ht),mul_zero]
      exact bot_le
  have hUpper : (∫⁻ h in Icc a (2*a), F h) ≤ ∫⁻ _ in Icc a (2*a), C := by
    apply setLIntegral_mono' measurableSet_Icc
    exact hBound
  have hFin : (∫⁻ h in Icc a (2*a), F h) < ⊤ := by
    apply hUpper.trans_lt
    rw [setLIntegral_const,Real.volume_Icc]
    exact ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top
  have hTail : (∫⁻ t in Ici (2*a), g t) < ⊤ := by
    by_contra! hn
    have he : (∫⁻ t in Ici (2*a), g t) = ⊤ := top_unique hn
    rw [he,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))] at hLower
    exact hFin.ne (top_unique hLower)
  have hLocal : (∫⁻ t in Ioc (1:Real) (2*a), g t) < ⊤ := by
    have hh : (∫⁻ t in Ioc (1:Real) (2*a), g t) ≤ ∫⁻ _ in Ioc (1:Real) (2*a), (1:ENNReal) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      have ht0 : 0<t := by linarith [ht.1]
      have h1 : 1/t ≤ 1 := (div_le_iff₀ ht0).2 (by linarith [ht.1])
      calc
        g t ≤ ENNReal.ofReal (1/t)*1 := by dsimp [g]; gcongr; exact hf1 t
        _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal h1
    apply hh.trans_lt
    rw [setLIntegral_const,one_mul,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hCover : Ioi (1:Real) ⊆ Ioc 1 (2*a) ∪ Ici (2*a) := by
    intro t ht
    by_cases h : t ≤ 2*a
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr (le_of_not_ge h)
  change (∫⁻ t in Ioi (1:Real), g t) < ⊤
  exact (lintegral_mono_set hCover).trans_lt
    ((lintegral_union_le g (Ioc 1 (2*a)) (Ici (2*a))).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hLocal,hTail⟩))
