-- Prove2me | solution 1 for Kyprianou.Ch05.exercise55CreepingZeroFiniteActivityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:45:22.914234+00:00
-- url     : https://prove2.me/submissions/9507b031-e144-43b1-b291-4e4876969ad9

import Theorems.hex_28.hex_c7.Thm_Kyprianou_Ch05_finiteActivityZeroDriftLaplaceBoundV1
import Theorems.hex_b8.hex_3b.Thm_Kyprianou_Ch05_subordinatorZeroAtomLowerBoundOfLaplaceBoundV1
import Theorems.hex_87.hex_c7.Thm_Kyprianou_Ch05_aeExistsOfMeasureRealLowerBoundOneV1
import Theorems.hex_88.hex_59.Thm_Kyprianou_Ch05_exponentialCreepingMomentZeroOfPassageRightFlatV1
import Theorems.hex_92.hex_45.Thm_Kyprianou_Ch05_exponentialCreepingMomentZeroOfRightFlatV1
import Theorems.hex_e6.hex_a7.Thm_Kyprianou_Ch05_subordinator_zero_of_unitLaplace
import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Theorems.hex_27.hex_12.Thm_Kyprianou_Ch05_jointMonotonePassageClockNonnegativeV1
import Theorems.hex_9c.hex_a0.Thm_Kyprianou_Ch05_unkilledPathClockFiniteOfPositiveExponentV1
import Theorems.hex_1b.hex_87.Thm_Kyprianou_Ch05_strictClockStoppedProductNonnegativeV1
import Theorems.hex_c0.hex_6a.Thm_Kyprianou_Ch05_pathClockStoppedMarkAEMeasurableV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFinite : Pi (Set.Ioi (0 : ℝ)) ≠ ⊤)
    (hd : d = 0) :
    ∀ alpha x : ℝ, 0 ≤ alpha → 0 < x →
      exponentialCreepingMoment P Y death alpha x = 0  := by
  classical
  subst d
  intro alpha x ha hx
  by_cases hzero : Phi 1 = 0
  · have hpath := subordinator_zero_of_unitLaplace P Y hKilled.1.1 hKilled.1.2
      1 (by norm_num) (fun n => by rw [hLaplaceLaw _ 1 (by norm_num),hzero]; simp)
    apply exponentialCreepingMomentZeroOfRightFlatV1 P Y death hKilled.1.2 _ alpha x
    filter_upwards [hpath] with w hw
    intro t
    exact ⟨t+1,lt_add_of_pos_right _ zero_lt_one,by rw [hw,hw]⟩
  · have hL (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
        (∫ w, Real.exp (-b*Y t w) ∂P) = Real.exp (-(t:ℝ)*(Phi b-0)) := by
      simpa using hLaplaceLaw t b hb
    have hpos : 0 < Phi 1 := lt_of_le_of_ne
      (passageExponentGeKillingV1 0 0 Pi Phi hTriplet 1 (by norm_num)) (Ne.symm hzero)
    obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockNonnegativeV1
    have hTm' : Measurable (fun f => T (x,f)) :=
      hTm.comp (measurable_const.prodMk measurable_id)
    have hfin := unkilledPathClockFiniteOfPositiveExponentV1 P Y death 0 Phi hKilled
      hL hpos x hx.le (fun f => T (x,f)) (fun f => hT x f hx.le)
    let W : Omega → (NNReal → ℝ) := fun w t => Y t w
    let r : Omega → NNReal := fun w => (T (x,W w)).toNNReal
    let I : Omega → NNReal × ℝ := fun w => (r w,Y (r w) w)
    let V : Omega → (NNReal → ℝ) := fun w u => Y (r w+u) w-Y (r w) w
    have hW : AEMeasurable W P :=
      Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
        (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
    obtain ⟨hI,hV⟩ := pathClockStoppedMarkAEMeasurableV1 P Y hKilled.1.1 _ hTm'
    have hMap := strictClockStoppedProductNonnegativeV1 P Y hKilled.1.1 hKilled.1.2
      x hx.le T hTm hT hfin
    have : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW
    have : IsProbabilityMeasure (P.map I) := Measure.isProbabilityMeasure_map hI
    have hVM : P.map V = P.map W := by
      calc
        _ = (P.map (fun w => (I w,V w))).map Prod.snd :=
          (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hI.prodMk hV)).symm
        _ = _ := by rw [hMap,Measure.map_snd_prod,measure_univ,one_smul]
    let t : ℕ → NNReal := fun n => 1/((n:NNReal)+1)
    let A : ℕ → Set (NNReal → ℝ) := fun n => {f | f (t n) = 0}
    let c : ℕ → ℝ := fun n => Real.exp (-(t n : ℝ)*(Pi (Ioi 0)).toReal)
    have ht : ∀ n, 0 < t n := fun n => by dsimp [t]; positivity
    have hA : ∀ n, MeasurableSet (A n) := fun n =>
      (measurable_pi_apply (t n)) (measurableSet_singleton 0)
    have hc : Tendsto c atTop (nhds 1) := by
      have ht0 : Tendsto (fun n : ℕ => (t n : ℝ)) atTop (nhds 0) := by
        simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have he := Real.continuous_exp.continuousAt.tendsto.comp
        (ht0.neg.mul_const (Pi (Ioi (0:ℝ))).toReal)
      simpa [c,Function.comp_def] using he
    have hb : ∀ n, c n ≤ ((P.map W) (A n)).toReal := by
      intro n
      rw [Measure.map_apply_of_aemeasurable hW (hA n)]
      have hnon : ∀ᵐ w ∂P, 0 ≤ Y (t n) w := by
        filter_upwards [hKilled.1.2] with w hm
        rw [← congrFun hKilled.1.1.start_zero w]
        exact hm bot_le
      refine subordinatorZeroAtomLowerBoundOfLaplaceBoundV1 P (Y (t n))
        (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1 (t n)) hnon (c n) ?_
      intro k
      rw [hLaplaceLaw (t n) k (by positivity)]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left
        (finiteActivityZeroDriftLaplaceBoundV1 Pi Phi hTriplet hFinite k (by positivity))
        (neg_nonpos.mpr (NNReal.coe_nonneg _))
    have hv0 := aeExistsOfMeasureRealLowerBoundOneV1 (P.map W) A hA c hc hb
    rw [← hVM] at hv0
    have hv := ae_of_ae_map hV hv0
    apply exponentialCreepingMomentZeroOfPassageRightFlatV1 P Y death hKilled.1.2 alpha x
    filter_upwards [hv,hfin,hKilled.1.2] with w hw hf hm
    intro hp
    have hd := hKilled.2.2.2.1 rfl w
    have hc' := strictKilledClockFromUnkilledV1 Y death x w (T (x,W w))
      (hT x _ hx.le hm (congrFun hKilled.1.1.start_zero w))
    have hlt : T (x,W w) < (death w : ENNReal) := by
      rw [hd]
      exact lt_top_iff_ne_top.mpr hf
    rw [if_pos hlt] at hc'
    have he : passageFiniteTime Y death x w = r w := congrArg ENNReal.toNNReal hc'
    obtain ⟨n,hn⟩ := hw
    change V w (t n) = 0 at hn
    refine ⟨r w+t n,by rw [he]; exact lt_add_of_pos_right _ (ht n),?_⟩
    rw [he]
    exact sub_eq_zero.mp hn
