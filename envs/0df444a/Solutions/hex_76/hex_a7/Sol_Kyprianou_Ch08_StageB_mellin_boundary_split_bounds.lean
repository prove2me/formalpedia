-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.mellin_boundary_split_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:23:59.100856+00:00
-- url     : https://prove2.me/submissions/78e0c985-7d6f-4c28-a387-69f73b1a6dca

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
set_option autoImplicit false

theorem solution (G : ℝ → ℝ) (hG : Measurable G)
    (hGn : ∀ u : ℝ, 0 < u → 0 ≤ G u)
    (δ ε ν ν₀ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hν : 0 < ν) (hν₀ : ν ≤ ν₀)
    (hI : IntegrableOn (fun u : ℝ => G u * u ^ (ν₀ - 1)) (Ioi 0))
    (hClose : ∀ u ∈ Ioc (0 : ℝ) δ, 1 - ε ≤ G u ∧ G u ≤ 1 + ε) :
    IntegrableOn (fun u : ℝ => G u * u ^ (ν - 1)) (Ioi 0) ∧
    (1 - ε) * δ ^ ν ≤ ν * (∫ u in Ioi (0 : ℝ), G u * u ^ (ν - 1)) ∧
    ν * (∫ u in Ioi (0 : ℝ), G u * u ^ (ν - 1)) ≤
      (1 + ε) * δ ^ ν + ν *
        (δ ^ (-ν₀) * (∫ u in Ioi δ, G u * u ^ (ν₀ - 1))) := by
  let p := fun u : ℝ => u ^ (ν - 1)
  let f := fun u : ℝ => G u * u ^ (ν - 1)
  let f₀ := fun u : ℝ => G u * u ^ (ν₀ - 1)
  let C := δ ^ (-ν₀)
  let A := Ioc (0 : ℝ) δ
  let B := Ioi δ
  have hFm : Measurable f := by
    dsimp [f]
    fun_prop
  have hFp (u : ℝ) (hu : 0 < u) : 0 ≤ f u :=
    mul_nonneg (hGn u hu) (Real.rpow_nonneg hu.le _)
  have hAI : IntegrableOn p A := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν - 1))
  have hsmall (u : ℝ) (hu : u ∈ A) :
      (1 - ε) * p u ≤ f u ∧ f u ≤ (1 + ε) * p u :=
    ⟨mul_le_mul_of_nonneg_right (hClose u hu).1 (Real.rpow_nonneg hu.1.le _),
      mul_le_mul_of_nonneg_right (hClose u hu).2 (Real.rpow_nonneg hu.1.le _)⟩
  have hI₁ : IntegrableOn f A :=
    (hAI.const_mul (1+ε)).mono_nonneg hFm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun u hu => hFp u hu.1))
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun u hu => (hsmall u hu).2))
  have hTail (u : ℝ) (hu : u ∈ B) : f u ≤ C * f₀ u := by
    have hu0 : 0 < u := hδ.trans hu
    have hmono : u ^ (ν - ν₀) ≤ C :=
      (Real.rpow_le_rpow_of_nonpos hδ hu.le (sub_nonpos.mpr hν₀)).trans
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith))
    have hfac : f u = u ^ (ν - ν₀) * f₀ u := by
      dsimp [f, f₀]
      rw [show ν - 1 = (ν - ν₀) + (ν₀ - 1) by ring, Real.rpow_add hu0]
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hmono
      (mul_nonneg (hGn u hu0) (Real.rpow_nonneg hu0.le _))
  have hI₀ : IntegrableOn (fun u => C * f₀ u) B :=
    (hI.mono_set (show B ⊆ Ioi 0 from fun _ hu => hδ.trans hu)).const_mul C
  have hI₂ : IntegrableOn f B :=
    hI₀.mono_nonneg hFm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun u hu => hFp u (hδ.trans hu)))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hTail))
  have hM : ν * (∫ u in A, p u) = δ ^ ν := by
    change ν * (∫ u in Ioc (0 : ℝ) δ, u ^ (ν - 1)) = _
    rw [← intervalIntegral.integral_of_le hδ.le,
      integral_rpow (Or.inl (by linarith : -1 < ν - 1)),
      show ν - 1 + 1 = ν by ring, Real.zero_rpow hν.ne', sub_zero]
    field_simp [hν.ne']
  have hLo := setIntegral_mono_on (hAI.const_mul (1-ε)) hI₁ measurableSet_Ioc
    (fun u hu => (hsmall u hu).1)
  have hHi := setIntegral_mono_on hI₁ (hAI.const_mul (1+ε)) measurableSet_Ioc
    (fun u hu => (hsmall u hu).2)
  rw [integral_const_mul] at hLo hHi
  have hPos : 0 ≤ ∫ u in B, f u :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => hFp u (hδ.trans hu))
  have hBD := setIntegral_mono_on hI₂ hI₀ measurableSet_Ioi hTail
  rw [integral_const_mul] at hBD
  have hset : A ∪ B = Ioi 0 := Ioc_union_Ioi_eq_Ioi hδ.le
  have hSplit : (∫ u in Ioi (0 : ℝ), f u) = (∫ u in A, f u) + (∫ u in B, f u) := by
    rw [← hset, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI₁ hI₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hset]
    exact hI₁.union hI₂
  · change (1 - ε) * δ ^ ν ≤ ν * (∫ u in Ioi (0 : ℝ), f u)
    rw [hSplit]
    calc
      _ = ν * ((1-ε) * ∫ u in A, p u) := by rw [← hM]; ring
      _ ≤ ν * (∫ u in A, f u) := mul_le_mul_of_nonneg_left hLo hν.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPos) hν.le
  · change ν * (∫ u in Ioi (0 : ℝ), f u) ≤ (1 + ε) * δ ^ ν + ν * (C * ∫ u in B, f₀ u)
    rw [hSplit]
    calc
      _ ≤ ν * (((1+ε) * ∫ u in A, p u) + C * ∫ u in B, f₀ u) :=
        mul_le_mul_of_nonneg_left (add_le_add hHi hBD) hν.le
      _ = _ := by rw [← hM]; ring
