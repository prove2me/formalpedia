-- Prove2me | solution 1 for Kyprianou.Ch06.finiteClockPositiveKillingExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:45:34.846996+00:00
-- url     : https://prove2.me/submissions/2d93b415-43e6-4020-958b-a29dd5d1e411

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- A finite total clock and an exponential inverse-survival law force strictly positive killing. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (L : NNReal → Omega → NNReal)
    (hFinite : ∀ᵐ w ∂P, ∃ a : NNReal, ∀ t : NNReal, L t w ≤ a)
    (k : ℝ)
    (hLaw : ∀ s : NNReal, (∫ w, if inverseLocalTime L s w = ⊤ then (0:ℝ)
      else 1 ∂P) = Real.exp (-(s:ℝ)*k)) : 0 < k := by
  by_contra! hk
  have hzero (n : ℕ) : ∀ᵐ w ∂P, inverseLocalTime L (n:NNReal) w ≠ ⊤ := by
    let T := inverseLocalTime L (n:NNReal)
    let f (w : Omega) := if T w = ⊤ then (0:ℝ) else 1
    have hI : (∫ w, f w ∂P) = Real.exp (-(n:ℝ)*k) := by simpa [f,T] using hLaw (n:NNReal)
    have hfi : Integrable f P := by
      by_contra hn
      rw [integral_undef hn] at hI
      exact (Real.exp_pos _).ne' hI.symm
    have hbd (w : Omega) : f w ≤ 1 := by
      dsimp [f]
      split_ifs <;> norm_num
    have hi := integral_mono_ae hfi (integrable_const (1:ℝ)) (Eventually.of_forall hbd)
    have h1 : 1 ≤ ∫ w, f w ∂P := by
      rw [hI]
      exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n)) hk)
    have hEq : (∫ w, f w ∂P) = 1 := le_antisymm (by simpa [Measure.real,measure_univ] using hi) h1
    have hz : (∫ w, 1-f w ∂P) = 0 := by
      rw [integral_sub (integrable_const 1) hfi,hEq]
      simp [Measure.real,measure_univ]
    have hAE := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun w => sub_nonneg.mpr (hbd w))
      ((integrable_const 1).sub hfi)).mp hz
    filter_upwards [hAE] with w hw
    change 1-f w = 0 at hw
    intro ht
    simp [f,T,ht] at hw
  have hAll := ae_all_iff.mpr hzero
  have hFalse : ∀ᵐ w ∂P, False := by
    filter_upwards [hAll,hFinite] with w hw hfin
    obtain ⟨a,ha⟩ := hfin
    obtain ⟨n,hn⟩ := exists_nat_gt a
    apply hw n
    unfold inverseLocalTime
    have hempty : {t : NNReal | (n:NNReal) < L t w} = ∅ := by
      ext t
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact not_lt_of_ge ((ha t).trans hn.le)
    rw [hempty,image_empty,sInf_empty]
  have hP : P = 0 := by simpa using hFalse
  have h := measure_univ (μ := P)
  rw [hP] at h
  simp at h
