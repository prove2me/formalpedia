-- Prove2me | solution 1 for Kyprianou.Ch06.snFiniteMeanLargeNegativeJumpIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:52:09.361682+00:00
-- url     : https://prove2.me/submissions/809a4229-d702-41b7-88fb-fbb9b51c5d88

import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_ea.hex_ab.Thm_Kyprianou_Ch03_momentMarginalLargeSmallFactorizationV1
import Theorems.hex_ac.hex_5e.Thm_Kyprianou_Ch03_momentLargeJumpLawCriterionV1
import Theorems.hex_9b.hex_35.Thm_Kyprianou_Ch03_momentSubmulProductSumIffV1
import Theorems.hex_78.hex_11.Thm_Kyprianou_Ch03_momentSubmulLightLawIntegrableV1
import Theorems.hex_0f.hex_74.Thm_Kyprianou_Ch03_momentLightMarginalExpAbsV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 ProbabilityTheory Set
/-- Finite first moment of the large-jump component and its integrated negative tail. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu) :
    IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) nu := by
  let Z : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
  have hZeq : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t = 0
    · simp [Z, ht, hw]
    · simp [Z, ht]
  have hZlaw := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  obtain ⟨T, hb, hs2, hnu, hLK⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  have hZLK (t : NNReal) (xi : ℝ) :
      charFun (P.map (Z t)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    rw [Measure.map_congr (show Z t =ᵐ[P] X t from hZeq.mono (fun w hw => hw t))]
    exact hLK t xi
  let g : ℝ → ℝ := fun x => 1 + |x|
  have hg : Kyprianou.Ch03.IsSubmultiplicative g := by
    refine ⟨fun x => by dsimp [g]; positivity, 1, by norm_num, ?_⟩
    intro x y
    dsimp [g]
    nlinarith [abs_add_le x y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hgm : Measurable g := by fun_prop
  have hgb : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ x : ℝ, |x| ≤ R → g x ≤ M := by
    intro R hR
    exact ⟨1+R, fun x hx => add_le_add_right hx 1⟩
  have h1 : (0 : NNReal) < 1 := by norm_num
  obtain ⟨A, B, hA, hB, heq, hm, hn⟩ :=
    Kyprianou.Ch03.momentMarginalLargeSmallFactorizationV1 P Z hZlaw T hZLK 1 h1
  let _ : IsProbabilityMeasure A := hA
  let _ : IsProbabilityMeasure B := hB
  have hlight : Integrable g B :=
    Kyprianou.Ch03.momentSubmulLightLawIntegrableV1 B g hg hgm hgb
      (fun a ha => Kyprianou.Ch03.momentLightMarginalExpAbsV1 T 1 h1 B hn a ha)
  have hlarge := Kyprianou.Ch03.momentLargeJumpLawCriterionV1 T 1 h1 A hm g hg hgm
  have hsum := Kyprianou.Ch03.momentSubmulProductSumIffV1 A B g hg hgm hlight
  have hcoord : AEMeasurable (Z 1) P := by simpa [Z] using (hX.1 1).aemeasurable
  have hmoment : Integrable (fun w => g (Z 1 w)) P := by
    simpa [g, Z] using (integrable_const (1 : ℝ)).add hMean.1.abs
  have hmap : Integrable g (P.map (Z 1)) :=
    (integrable_map_measure hgm.aestronglyMeasurable hcoord).mpr hmoment
  rw [heq] at hmap
  have hl := hlarge.mp (hsum.mp hmap)
  rw [hnu] at hl
  let Q : Measure ℝ := nu.restrict {x : ℝ | 1 ≤ |x|}
  have hfin : (∫⁻ y, ‖g y‖ₑ ∂Q) < ⊤ := by
    exact hasFiniteIntegral_iff_enorm.mp hl.hasFiniteIntegral
  have hneg : nu (Ici 0) = 0 := by
    have hu : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext y
      simp [le_iff_lt_or_eq, eq_comm]
    rw [hu]
    apply le_antisymm _ bot_le
    calc
      nu (Ioi 0 ∪ {0}) ≤ nu (Ioi 0) + nu {0} := measure_union_le _ _
      _ = 0 := by rw [hNoPositiveJumps, hTriplet.1, add_zero]
  have hLarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) nu := by
    have hi : Integrable (fun y : ℝ => y) Q := by
      apply hl.mono' continuous_id.aestronglyMeasurable
      exact Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs]
        dsimp [g]
        linarith)
    apply hi.mono_measure
    apply Measure.restrict_mono
    · intro y hy
      change y ≤ -1 at hy
      change 1 ≤ |y|
      rw [abs_of_nonpos (by linarith)]
      linarith
    · exact le_rfl
  exact hLarge
