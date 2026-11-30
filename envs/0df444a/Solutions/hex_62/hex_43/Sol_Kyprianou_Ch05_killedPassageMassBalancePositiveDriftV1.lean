-- Prove2me | solution 1 for Kyprianou.Ch05.killedPassageMassBalancePositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:30:59.724104+00:00
-- url     : https://prove2.me/submissions/05f468a9-f48e-4f80-8182-e704bccb1b69

import Theorems.hex_7b.hex_be.Thm_Kyprianou_Ch05_killedPassageMassTailPositiveEtaGeneralV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_bf.hex_3b.Thm_Kyprianou_Ch05_killedLaplaceExponentDriftLowerBoundV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Finite passage plus killing before passage partitions total probability: for positive killing use the tail formula and the total potential mass, and for zero killing use almost-sure passage. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hd : 0 < d)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (x : ℝ) (hx : 0 ≤ x) :
    P {w | PassageFinite Y death x w} + ENNReal.ofReal eta * U 0 (Iic x) = 1 := by
  rcases eq_or_lt_of_le hTriplet.1 with he | he
  · subst eta
    have hpos : 0 < Phi 1 := by
      have hb := killedLaplaceExponentDriftLowerBoundV1 0 d Pi Phi hTriplet 1 (by norm_num)
      linarith
    have hL (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
        (∫ w, Real.exp (-b*Y t w) ∂P) = Real.exp (-(t:ℝ)*Phi b) := by
      simpa using hLaplaceLaw t b hb
    have h := unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled hL hpos x
    have hm : P {w | PassageFinite Y death x w} = 1 := by
      have heq : {w | PassageFinite Y death x w} =ᵐ[P] (Set.univ : Set Omega) := by
        filter_upwards [h] with w hw
        exact propext (iff_true_intro hw)
      rw [measure_congr heq,measure_univ]
    rw [hm]
    simp
  · rw [killedPassageMassTailPositiveEtaGeneralV1 P Y death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw U hPotential he x hx,← mul_add]
    have hunion : Ioi x ∪ Iic x = (Set.univ : Set ℝ) := by
      ext y
      simp only [Set.mem_union,Set.mem_Ioi,Set.mem_Iic,Set.mem_univ,iff_true]
      exact lt_or_ge x y
    have hdis : Disjoint (Ioi x) (Iic x) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      exact (not_lt_of_ge (show z ≤ x from hz')) (show x < z from hz)
    rw [← measure_union hdis measurableSet_Iic,hunion]
    have hp : Phi 0 = eta := by
      rw [hTriplet.2.2.2.2 0 le_rfl]
      simp
    have hmass := killedPotential_laplaceTransform P Y death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw U hPotential 0 le_rfl 0 le_rfl
    have hu : U 0 univ = (ENNReal.ofReal eta)⁻¹ := by
      simpa [hp] using hmass
    rw [hu,ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr he)) ENNReal.ofReal_ne_top]
