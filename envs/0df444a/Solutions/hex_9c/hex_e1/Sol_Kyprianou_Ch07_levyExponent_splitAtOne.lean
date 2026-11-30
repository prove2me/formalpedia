-- Prove2me | solution 1 for Kyprianou.Ch07.levyExponent_splitAtOne
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T15:19:28.590601+00:00
-- url     : https://prove2.me/submissions/9be44e84-b24e-49b7-a82b-dc78d985b94c

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (H : Omega → Real)
    (d alpha : Real) (PiH : Measure Real)
    (hHMeasurable : Measurable H)
    (hHNonnegative : ∀ᵐ omega ∂P, 0 ≤ H omega)
    (hD : 0 ≤ d)
    (hAlpha : 0 < alpha)
    (hPiPositiveSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hPiLevy : (∫⁻ x : Real in Set.Ioi 0,
      ENNReal.ofReal (min 1 x) ∂PiH) < ⊤)
    (hLaplace : ∀ theta : Real, 0 ≤ theta →
       (∫ omega, Real.exp (-theta * H omega) ∂P) =
        Real.exp (-(d * theta +
          ∫ x : Real in Set.Ioi (0 : Real),
            (1 - Real.exp (-theta * x)) ∂PiH)))
    (hRegularPi : Kyprianou.Ch05.RegularlyVaryingAtInfinity
       (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha)) :
    PiH.restrict (Set.Ioi (0 : Real)) =
        PiH.restrict (Set.Ioc (0 : Real) 1) + PiH.restrict (Set.Ioi (1 : Real)) ∧
      ∀ theta : Real, 0 ≤ theta →
        (∫ x : Real in Set.Ioi (0 : Real), (1 - Real.exp (-theta * x)) ∂PiH) =
          (∫ x : Real in Set.Ioc (0 : Real) 1, (1 - Real.exp (-theta * x)) ∂PiH) +
            ∫ x : Real in Set.Ioi (1 : Real), (1 - Real.exp (-theta * x)) ∂PiH := by
  -- (a) The measure split: restriction additivity over the disjoint
  -- partition (0, ∞) = (0, 1] ∪ (1, ∞); the cut point 1 lies in the Ioc side.
  have hA : PiH.restrict (Set.Ioi (0 : Real)) =
      PiH.restrict (Set.Ioc (0 : Real) 1) + PiH.restrict (Set.Ioi (1 : Real)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0 : Real) ≤ 1 by norm_num)]
    exact Measure.restrict_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
  refine ⟨hA, ?_⟩
  intro theta htheta
  -- Pointwise bound on (0, ∞): ‖1 - e^{-θx}‖ ≤ max 1 θ * min 1 x.
  have hbound : ∀ x : Real, 0 < x →
      ‖1 - Real.exp (-theta * x)‖ ≤ max 1 theta * min 1 x := by
    intro x hx
    have htx : 0 ≤ theta * x := mul_nonneg htheta hx.le
    have hexp_le : Real.exp (-theta * x) ≤ 1 := by
      rw [show (-theta * x) = -(theta * x) by ring]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr htx)
    have hnonneg : 0 ≤ 1 - Real.exp (-theta * x) := sub_nonneg.mpr hexp_le
    have hle_tx : 1 - Real.exp (-theta * x) ≤ theta * x := by
      have h := Real.add_one_le_exp (-(theta * x))
      rw [show (-(theta * x)) = -theta * x by ring] at h
      linarith
    have hle_one : 1 - Real.exp (-theta * x) ≤ 1 :=
      sub_le_self 1 (Real.exp_pos _).le
    have hmin : 1 - Real.exp (-theta * x) ≤ min 1 (theta * x) :=
      le_min hle_one hle_tx
    have hmin2 : min 1 (theta * x) ≤ max 1 theta * min 1 x := by
      rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_right hx1]
        exact le_trans (min_le_right 1 (theta * x))
          (mul_le_mul_of_nonneg_right (le_max_right 1 theta) hx.le)
      · rw [min_eq_left hx1]
        calc min 1 (theta * x) ≤ 1 := min_le_left 1 (theta * x)
          _ ≤ max 1 theta * 1 := by
              rw [mul_one]; exact le_max_left 1 theta
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact le_trans hmin hmin2
  -- Measurability of the integrand.
  have hf_meas : Measurable (fun x : Real => 1 - Real.exp (-theta * x)) :=
    measurable_const.sub (Real.measurable_exp.comp (measurable_id.const_mul (-theta)))
  -- Finite integral against the (0, ∞)-restriction, from hPiLevy.
  have hHFI : HasFiniteIntegral (fun x : Real => 1 - Real.exp (-theta * x))
      (PiH.restrict (Set.Ioi 0)) := by
    rw [hasFiniteIntegral_iff_norm]
    calc (∫⁻ a, ENNReal.ofReal ‖1 - Real.exp (-theta * a)‖
          ∂(PiH.restrict (Set.Ioi 0)))
        ≤ ∫⁻ a, ENNReal.ofReal (max 1 theta) * ENNReal.ofReal (min 1 a)
            ∂(PiH.restrict (Set.Ioi 0)) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
          exact le_trans (ENNReal.ofReal_le_ofReal (hbound a ha))
            (ENNReal.ofReal_mul (zero_le_one.trans (le_max_left 1 theta))).le
      _ = ENNReal.ofReal (max 1 theta) *
            (∫⁻ a in Set.Ioi 0, ENNReal.ofReal (min 1 a) ∂PiH) := by
          have hmeas : Measurable (fun a : Real => ENNReal.ofReal (min 1 a)) :=
            ENNReal.measurable_ofReal.comp (measurable_const.min measurable_id)
          rw [lintegral_const_mul _ hmeas]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPiLevy
  have hInt0 : Integrable (fun x : Real => 1 - Real.exp (-theta * x))
      (PiH.restrict (Set.Ioi 0)) :=
    ⟨hf_meas.aestronglyMeasurable, hHFI⟩
  have hInt0' : IntegrableOn (fun x : Real => 1 - Real.exp (-theta * x))
      (Set.Ioi 0) PiH := hInt0
  have hIntSmall : Integrable (fun x : Real => 1 - Real.exp (-theta * x))
      (PiH.restrict (Set.Ioc 0 1)) :=
    hInt0'.mono_set Set.Ioc_subset_Ioi_self
  have hIntLarge : Integrable (fun x : Real => 1 - Real.exp (-theta * x))
      (PiH.restrict (Set.Ioi 1)) :=
    hInt0'.mono_set (Set.Ioi_subset_Ioi (show (0 : Real) ≤ 1 by norm_num))
  -- (b) The integral split: rewrite by (a), then additivity in the measure.
  rw [hA]
  exact integral_add_measure hIntSmall hIntLarge
