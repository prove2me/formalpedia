-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compact_weighted_laplace_cluster_representation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:45:13.499258+00:00
-- url     : https://prove2.me/submissions/04f145b3-107f-456a-893a-89e4378d1a87

import Theorems.hex_25.hex_47.Thm_Kyprianou_Ch10_Parallel_finite_measure_compact_test_limits
import Theorems.hex_86.hex_0d.Thm_Kyprianou_Ch10_Grey_continuous_compensated_laplace_kernel_extended
import Theorems.hex_b2.hex_c7.Thm_Kyprianou_Ch10_Grey_weighted_integral_of_compensated_laplace_kernel
import Theorems.hex_85.hex_9a.Thm_Kyprianou_Ch10_Grey_weighted_laplace_second_difference_mass
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (μ : ℕ → Measure Mass) [∀ n, IsFiniteMeasure (μ n)]
    (c : ℕ → Mass) (hc : ∀ n, c n ≠ ⊤) (d : ℕ → ℝ)
    (ψ : Time → ℝ)
    (hA : ∀ q : Time, Tendsto (fun n => d n * (q:ℝ) +
      (c n).toReal * ((∫ z, (expNegMass q z).toReal ∂μ n) - 1)) atTop (𝓝 (ψ q))) :
    ∃ M : FiniteMeasure Mass, ∀ q : Time, 0 < q →
      (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2) ∂(M : Measure Mass)) =
        ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1) := by
  let L (n : ℕ) (q : Time) := ∫ z, (expNegMass q z).toReal ∂μ n
  let A (n : ℕ) (q : Time) := d n * (q:ℝ) + (c n).toReal * (L n q - 1)
  let W := fun z : Mass => Real.toNNReal (((expNegMass 0 z).toReal - (expNegMass 1 z).toReal)^2)
  let ν := fun n => c n • (μ n).withDensity (fun w => (W w : Mass))
  have hm (n : ℕ) : ν n univ < ⊤ ∧ (ν n).real univ = (c n).toReal * (L n 2 - 2*L n 1 + L n 0) :=
    Kyprianou.Ch10.Grey.weighted_laplace_second_difference_mass (μ n) (c n) (hc n)
  let ρ : ℕ → FiniteMeasure Mass := fun n => ⟨ν n, ⟨(hm n).1⟩⟩
  have he (n : ℕ) : (FiniteMeasure.mass (ρ n) : ℝ) = A n 2 - 2 * A n 1 + A n 0 := by
    change (((ν n) univ).toNNReal : ℝ) = _
    rw [ENNReal.coe_toNNReal_eq_toReal]
    change (ν n).real univ = _
    rw [(hm n).2]
    simp only [A, NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_zero, mul_zero, mul_one, zero_add]
    ring
  have ht := ((hA 2).sub ((hA 1).const_mul 2)).add (hA 0)
  have ht' : Tendsto (fun n => (FiniteMeasure.mass (ρ n) : ℝ)) atTop (𝓝 (ψ 2 - 2*ψ 1 + ψ 0)) := by
    exact ht.congr (fun n => (he n).symm)
  let C := (|ψ 2 - 2*ψ 1 + ψ 0| + 1).toNNReal
  have hb : ∀ᶠ n in atTop, FiniteMeasure.mass (ρ n) ≤ C := by
    have hc' : (C : ℝ) = |ψ 2 - 2*ψ 1 + ψ 0| + 1 :=
      Real.coe_toNNReal _ (by positivity)
    have hlt : ψ 2 - 2*ψ 1 + ψ 0 < (C : ℝ) := by rw [hc']; linarith [le_abs_self (ψ 2-2*ψ 1+ψ 0)]
    filter_upwards [ht' (Iio_mem_nhds hlt)] with n hn
    exact NNReal.coe_le_coe.mp (le_of_lt (show (FiniteMeasure.mass (ρ n) : ℝ) < C from hn))
  obtain ⟨M,hM⟩ := Kyprianou.Ch10.Parallel.finite_measure_compact_test_limits ρ C hb
  refine ⟨M,?_⟩
  intro q hq
  let G := fun z : Mass =>
      if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2
  let Gc : C(Mass, ℝ) := ⟨G, Kyprianou.Ch10.Grey.continuous_compensated_laplace_kernel_extended q
    (by exact_mod_cast hq)⟩
  refine hM Gc _ ?_
  have hLim := ((hA q).sub (hA 0)).add (((hA 0).sub (hA 1)).const_mul (q:ℝ))
  apply hLim.congr
  intro n
  change A n q - A n 0 + (q:ℝ)*(A n 0 - A n 1) = ∫ z, G z ∂ν n
  rw [Kyprianou.Ch10.Grey.weighted_integral_of_compensated_laplace_kernel (μ n) (c n) q]
  simp only [A, L, NNReal.coe_zero, NNReal.coe_one]
  ring
