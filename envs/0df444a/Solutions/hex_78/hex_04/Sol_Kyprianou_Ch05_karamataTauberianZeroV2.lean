-- Prove2me | solution 1 for Kyprianou.Ch05.karamataTauberianZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:40:55.567044+00:00
-- url     : https://prove2.me/submissions/ce92ef2d-ff8b-4f2d-824d-e49280bcc643

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_dc.hex_0c.Thm_Kyprianou_Ch05_finiteLaplaceCompactMass
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch05_positiveLaplaceAntitoneSupported
import Theorems.hex_8a.hex_8b.Thm_Kyprianou_Ch05_laplaceTruncationAtInfinityV1
import Theorems.hex_eb.hex_fb.Thm_Kyprianou_Ch05_laplaceAsymptoticPositiveSmallMassV1
import Theorems.hex_11.hex_77.Thm_Kyprianou_Ch05_karamataZeroForwardFinite
import Theorems.hex_a6.hex_cf.Thm_Kyprianou_Ch05_karamataZeroReverseFinite
import Theorems.hex_98.hex_92.Thm_Kyprianou_Ch05_monotoneDensityZeroForward
import Theorems.hex_3c.hex_d0.Thm_Kyprianou_Ch05_monotoneDensityZeroReverse
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Localise to a finite measure, apply the zero-endpoint equivalence,
and transfer its cumulative and Laplace asymptotics back. -/
theorem solution
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L)
    (hRho : 0 ≤ rho)
    (hSupport : U (Set.Iio (0 : Real)) = 0)
    (hFiniteLaplace : ∃ s : Real, 0 < s ∧ positiveLaplace U s < ⊤) :
    ((Tendsto
        (fun theta : Real =>
          (positiveLaplace U theta).toReal /
            (theta ^ (-rho) * L (1 / theta)))
        atTop (nhds 1)) ↔
     (Tendsto
        (fun x : Real =>
          (cumulativePotential U x).toReal /
            (x ^ rho * L x / Real.Gamma (1 + rho)))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1))) ∧
    (0 < rho →
      ∀ (u : Real → Real),
        U = ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
          (fun x : Real => ENNReal.ofReal (u x)) →
        Measurable u →
        (∀ x : Real, 0 ≤ x → 0 ≤ u x) →
        UltimatelyMonotoneAtZero u →
        ((Tendsto
           (fun theta : Real =>
             (positiveLaplace U theta).toReal /
               (theta ^ (-rho) * L (1 / theta)))
           atTop (nhds 1)) ↔
         (Tendsto
           (fun x : Real =>
             u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
           (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)))) := by
  obtain ⟨s, hs, hf⟩ := hFiniteLaplace
  let l := nhdsWithin (0:ℝ) (Ioi 0)
  let V := U.restrict (Iic (1:ℝ))
  let D := fun t : ℝ => t^(-rho)*L (1/t)
  let B := fun x : ℝ => x^rho*L x / Real.Gamma (1+rho)
  have hfin := finiteLaplaceCompactMass U s hs hf
  have hUic : U (Iic (1:ℝ)) = U (Icc (0:ℝ) 1) := by
    apply measure_congr
    have hAE : ∀ᵐ z ∂U, 0 ≤ z := by
      rw [ae_iff]
      simp only [not_le]
      exact hSupport
    filter_upwards [hAE] with z hz
    apply propext
    change z ≤ 1 ↔ 0 ≤ z ∧ z ≤ 1
    simp [hz]
  have hVfin : V univ < ⊤ := by
    simp only [V, Measure.restrict_apply_univ, hUic]
    exact hfin 1
  have hVs : V (Iio 0) = 0 :=
    le_antisymm ((Measure.restrict_le_self (s := Iic 1)) _ |>.trans_eq hSupport) bot_le
  have hVL (t : ℝ) (ht : 0 < t) : positiveLaplace V t ≠ ⊤ := by
    have h0 : positiveLaplace V 0 = V univ := by simp [positiveLaplace]
    exact ((positiveLaplaceAntitoneSupported V hVs ht.le).trans_lt
      (h0 ▸ hVfin)).ne
  have hEq (x : ℝ) (hx : x ≤ 1) :
      cumulativePotential V x = cumulativePotential U x := by
    change (U.restrict (Iic 1)) (Icc 0 x) = U (Icc 0 x)
    have hsub : Icc (0:ℝ) x ⊆ Iic (1:ℝ) := fun _ hz => le_trans hz.2 hx
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub]
  have heq : (fun x => (cumulativePotential V x).toReal/B x) =ᶠ[l]
      (fun x => (cumulativePotential U x).toReal/B x) := by
    have hle : ∀ᶠ x in l, x ≤ 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id l (nhds 0)).eventually
        (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [hle] with x hx
    rw [hEq x hx]
  have hciff : Tendsto (fun x => (cumulativePotential V x).toReal/B x) l (nhds 1) ↔
      Tendsto (fun x => (cumulativePotential U x).toReal/B x) l (nhds 1) :=
    ⟨fun h => h.congr' heq, fun h => h.congr' heq.symm⟩
  have hliff (hm : 0 < (U (Icc 0 (1/2:ℝ))).toReal) :
      Tendsto (fun t => (positiveLaplace V t).toReal/D t) atTop (nhds 1) ↔
      Tendsto (fun t => (positiveLaplace U t).toReal/D t) atTop (nhds 1) := by
    have htr := laplaceTruncationAtInfinityV1 U s hs hSupport hf hm
    have hp := htr.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
    constructor
    · intro hv
      apply Tendsto.congr' _ (show Tendsto (fun t =>
        ((positiveLaplace U t).toReal/(positiveLaplace V t).toReal) *
        ((positiveLaplace V t).toReal/D t)) atTop (nhds 1) from
        by simpa only [V, one_mul] using htr.mul hv)
      filter_upwards [hp] with t ht
      change 0 < (positiveLaplace U t).toReal/(positiveLaplace V t).toReal at ht
      have hV0 : (positiveLaplace V t).toReal ≠ 0 := by
        intro hh
        rw [hh, div_zero] at ht
        exact lt_irrefl _ ht
      field_simp [hV0]
    · intro hu
      apply Tendsto.congr' _ (show Tendsto (fun t =>
        ((positiveLaplace U t).toReal/D t) /
        ((positiveLaplace U t).toReal/(positiveLaplace V t).toReal))
        atTop (nhds 1) from
        by
          have hh := hu.div htr (by norm_num : (1:ℝ) ≠ 0)
          simp only [div_self (by norm_num : (1:ℝ) ≠ 0)] at hh
          exact hh)
      filter_upwards [hp] with t ht
      change 0 < (positiveLaplace U t).toReal/(positiveLaplace V t).toReal at ht
      have hU0 : (positiveLaplace U t).toReal ≠ 0 := by
        intro hh
        rw [hh, zero_div] at ht
        exact lt_irrefl _ ht
      have hV0 : (positiveLaplace V t).toReal ≠ 0 := by
        intro hh
        rw [hh, div_zero] at ht
        exact lt_irrefl _ ht
      field_simp [hU0, hV0]
  have hcumMass (h : Tendsto (fun x => (cumulativePotential U x).toReal/B x)
      l (nhds 1)) : 0 < (U (Icc 0 (1/2:ℝ))).toReal := by
    have hsmall : ∀ᶠ x in l, x ≤ 1/2 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id l (nhds 0)).eventually
        (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    have hnear : ∀ᶠ x in l, 0 < x := self_mem_nhdsWithin
    have hpositive : ∀ᶠ x in l, 0 < (cumulativePotential U x).toReal := by
      filter_upwards [hnear, h.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))]
        with x hx hh
      have hB : 0 < B x :=
        div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (hL.1 x hx))
          (Real.Gamma_pos_of_pos (by linarith))
      exact (div_pos_iff.mp hh).elim (fun p => p.1)
        (fun n => False.elim ((not_lt_of_ge hB.le) n.2))
    obtain ⟨x,hx,hxl⟩ := (hpositive.and hsmall).exists
    exact hx.trans_le (ENNReal.toReal_mono (hfin _).ne
      (measure_mono (Icc_subset_Icc_right hxl)))
  have hIff : Tendsto (fun t => (positiveLaplace U t).toReal/D t) atTop (nhds 1) ↔
      Tendsto (fun x => (cumulativePotential U x).toReal/B x) l (nhds 1) := by
    constructor
    · intro h
      have hm := laplaceAsymptoticPositiveSmallMassV1 U L rho s hL hs hSupport hf h
      exact hciff.mp (karamataZeroForwardFinite V L rho hL hRho hVs hVL
        ((hliff hm).mpr h))
    · intro h
      exact (hliff (hcumMass h)).mp (karamataZeroReverseFinite V L rho hL hRho hVs hVL
        (hciff.mpr h))
  refine ⟨hIff, ?_⟩
  intro hr u hDensity hMeas hNonneg hMono
  exact hIff.trans ⟨monotoneDensityZeroForward U u L rho hL hr hDensity hNonneg
      hMeas hfin hMono,
    monotoneDensityZeroReverse U u L rho hL hr hDensity hNonneg hMeas hfin hMono⟩
