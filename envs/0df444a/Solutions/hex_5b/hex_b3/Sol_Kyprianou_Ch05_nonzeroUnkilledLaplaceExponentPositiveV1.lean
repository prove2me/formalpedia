-- Prove2me | solution 1 for Kyprianou.Ch05.nonzeroUnkilledLaplaceExponentPositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:12:39.45008+00:00
-- url     : https://prove2.me/submissions/9a41041c-f186-4c3c-ad75-be212721be77

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

lemma lp_conc (a u : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * (1 - Real.exp (-u)) ≤ 1 - Real.exp (-a * u) := by
  have h := convexOn_exp.2 (Set.mem_univ (-u)) (Set.mem_univ 0) ha0 (by linarith : 0 ≤ 1 - a)
    (by ring : a + (1 - a) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have : -a * u = a * -u := by ring
  rw [this]; linarith

theorem solution (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (h1 : 0 < Phi 1) :
    ∀ x, 0 < x → 0 < Phi x := by
  obtain ⟨-, hd, -, -, hPhi⟩ := h
  intro x hx
  have g_nonneg : ∀ θ, 0 ≤ θ → ∀ u ∈ Ioi (0:ℝ), 0 ≤ 1 - Real.exp (-θ * u) := by
    intro θ hθ u hu
    have : -θ * u ≤ 0 := by have := mul_nonneg hθ (le_of_lt hu); linarith
    linarith [Real.exp_le_one_iff.mpr this]
  rw [hPhi x hx.le]
  rcases hd.lt_or_eq with hd' | hd'
  · have hI : 0 ≤ ∫ u in Ioi (0:ℝ), (1 - Real.exp (-x * u)) ∂Pi :=
      setIntegral_nonneg measurableSet_Ioi (g_nonneg x hx.le)
    nlinarith [mul_pos hd' hx]
  · subst hd'
    rw [hPhi 1 zero_le_one] at h1
    simp only [zero_mul, add_zero, zero_add] at h1 ⊢
    have hint1 : IntegrableOn (fun u => 1 - Real.exp (-1 * u)) (Ioi 0) Pi :=
      Integrable.of_integral_ne_zero h1.ne'
    set m := min x 1 with hm
    set M := max x 1 with hM
    have hm0 : 0 < m := lt_min hx one_pos
    have hlow : ∀ u ∈ Ioi (0:ℝ), m * (1 - Real.exp (-1 * u)) ≤ 1 - Real.exp (-x * u) := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rcases le_total x 1 with hx1 | hx1
      · rw [hm, min_eq_left hx1]
        have := lp_conc x u hx.le hx1
        simpa using this
      · rw [hm, min_eq_right hx1, one_mul]
        have : -x * u ≤ -1 * u := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
    have hup : ∀ u ∈ Ioi (0:ℝ), 1 - Real.exp (-x * u) ≤ M * (1 - Real.exp (-1 * u)) := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rcases le_total x 1 with hx1 | hx1
      · rw [hM, max_eq_right hx1, one_mul]
        have : -1 * u ≤ -x * u := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
      · rw [hM, max_eq_left hx1]
        have h2 := lp_conc (1/x) (x * u) (by positivity) (by rw [div_le_one hx]; exact hx1)
        have e1 : -(1/x) * (x * u) = -1 * u := by field_simp
        rw [e1] at h2
        have e2 : -(x * u) = -x * u := by ring
        rw [e2] at h2
        have := mul_le_mul_of_nonneg_left h2 hx.le
        rw [← mul_assoc, mul_one_div_cancel hx.ne', one_mul] at this
        linarith
    have hintx : IntegrableOn (fun u => 1 - Real.exp (-x * u)) (Ioi 0) Pi := by
      refine Integrable.mono' (hint1.const_mul M) ?_ ?_
      · exact (by fun_prop : Continuous fun u : ℝ => 1 - Real.exp (-x * u)).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall (fun u hu => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg x hx.le u hu)]
        exact hup u hu
    calc (0:ℝ) < m * ∫ u in Ioi (0:ℝ), (1 - Real.exp (-1 * u)) ∂Pi := mul_pos hm0 h1
      _ = ∫ u in Ioi (0:ℝ), m * (1 - Real.exp (-1 * u)) ∂Pi := (integral_const_mul _ _).symm
      _ ≤ ∫ u in Ioi (0:ℝ), (1 - Real.exp (-x * u)) ∂Pi :=
          setIntegral_mono_on (hint1.const_mul m) hintx measurableSet_Ioi hlow
