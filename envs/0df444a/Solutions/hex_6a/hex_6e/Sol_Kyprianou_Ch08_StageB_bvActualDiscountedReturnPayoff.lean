-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvActualDiscountedReturnPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:34:29.97119+00:00
-- url     : https://prove2.me/submissions/452c76e5-ba59-451f-b56a-e30d0d7765a2

import Theorems.hex_3b.hex_0a.Thm_Kyprianou_Ch08_StageB_bvActualZeroReturnAfterRuinGeometry
import Theorems.hex_00.hex_45.Thm_Kyprianou_Ch08_StageB_bvActualNoEarlierOriginContact
import Theorems.hex_74.hex_20.Thm_Kyprianou_Ch08_StageB_firstZeroReturnClockAsRuinPlusFreshUpcrossing
import Theorems.hex_91.hex_53.Thm_Kyprianou_Ch08_StageB_discountedReturnFromStoppedClock
import Theorems.hex_c8.hex_d5.Thm_Kyprianou_Ch04_exercise41PositiveDepartureV7

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- For the actual origin return of a positive-drift BV Chapter 8 source,
    its discounted payoff equals the Esscher-weighted actual ruin payoff
    on the finite strict ruin event. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (A : SpectrallyNegativeLevy P F)
    (hBV : A.BoundedVariation) (hd : 0 < A.drift)
    (D : SpectrallyNegativeModel Ω P) (hA : ∀ᵐ w ∂P, ∀ t, A.X t w = D.X t w)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => A.X p.1 p.2))
    (hL : Measurable (fun p : ℝ≥0 × Ω => Function.leftLim (fun u => A.X u p.2) p.1))
    (p c : ℝ) :
    let τ := tauMinus A.X 0
    let E : Set Ω := {w | τ w ≠ ⊤}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Z : Ω → ℝ := fun w => -A.X (r w) w
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => A.X (r w+t) w - A.X (r w) w
    Measurable τ →
    (Measure.map (fun w => ((r w,Z w),Y w)) (P.restrict E) =
      ((P.restrict E).map (fun w => (r w,Z w))).prod (P.map (fun w t => A.X t w))) →
    (∀ z : ℝ, 0 ≤ z →
      (∫⁻ w, ENNReal.ofReal (discountedAt p (tauPlus A.X z w)) ∂P) =
        ENNReal.ofReal (Real.exp (-c*z))) →
    (∫⁻ w, ENNReal.ofReal (discountedAt p (hitNegative D.X 0 w)) ∂P) =
      ∫⁻ w in E, ENNReal.ofReal (Real.exp (-p * (r w : ℝ) + c * A.X (r w) w)) ∂P := by
  classical
  intro τ E r Z Y hτ hLaw hPass
  let L : ℝ≥0 → Ω → ℝ := fun t w => Function.leftLim (fun s => A.X s w) t
  let T := hitNegative A.X 0
  have hGeom := (bvActualZeroReturnAfterRuinGeometry P A hBV hd D hA hJ hL).1
  have hNeg : ∀ᵐ w ∂P, τ w ≠ ⊤ → A.X (r w) w < 0 := by
    simpa only [τ,r,tauMinus,neg_zero,and_comm,and_left_comm,and_assoc,eq_comm] using hGeom
  have hBefore := bvActualNoEarlierOriginContact P A hBV hd D hA
  have hDep := Kyprianou.Ch04.exercise41PositiveDepartureV7 P F A hBV hd
  have hEq : ∀ᵐ w ∂P, hitNegative D.X 0 w = T w := by
    filter_upwards [hA] with w hw
    simp only [T,hitNegative,hw]
  have hEm : MeasurableSet E := (hτ (measurableSet_singleton ⊤)).compl
  have hNe : ∀ᵐ w ∂(P.restrict E), 0 ≤ Z w := by
    filter_upwards [hNeg.filter_mono ae_restrict_le, self_mem_ae_restrict hEm] with w hw hM
    exact neg_nonneg.mpr (hw hM).le
  have hNever : ∀ᵐ w ∂P, τ w = ⊤ → T w = ⊤ := by
    filter_upwards [hBefore] with w hw htop
    have hA0 : {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ (t : WithTop ℝ≥0) = u ∧ A.X t w = -(0 : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨t,ht,rfl,hZ⟩
      have ht' := hw t ht (by simpa only [neg_zero] using hZ)
      change τ w ≤ (t : WithTop ℝ≥0) at ht'
      rw [htop] at ht'
      exact (not_le.mpr (WithTop.coe_lt_top t)) ht'
    change sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧
      (t : WithTop ℝ≥0) = u ∧ A.X t w = -(0 : ℝ)} = ⊤
    rw [hA0,sInf_empty]
  have hClock : ∀ᵐ w ∂P, τ w ≠ ⊤ →
      T w = (r w : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => Y w t) (Z w) () := by
    filter_upwards [hBefore,hDep,hNeg] with w hB hD hN hf
    have hr : τ w = (r w : WithTop ℝ≥0) := by
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      change τ w = (((τ w).untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0)
      rw [← hu,WithTop.untopD_coe]
    have hLj (t : ℝ≥0) (ht : 0 < t) :
        Tendsto (fun s => A.X s w) (𝓝[<] t) (𝓝 (L t w)) :=
      tendsto_leftLim_of_tendsto (A.leftLim w t ht)
    apply firstZeroReturnClockAsRuinPlusFreshUpcrossing (fun t => A.X t w) (fun t => L t w)
      (r w) (hN hf) (A.rightCont w) hLj
      (fun t ht => A.noPosJumps w t _ ht (hLj t ht)) hD
    intro t ht hZ
    apply WithTop.coe_le_coe.mp
    rw [← hr]
    exact hB t ht hZ
  calc
    _ = ∫⁻ w, ENNReal.ofReal (discountedAt p (T w)) ∂P := by
      apply lintegral_congr_ae
      exact hEq.mono fun w hw => congrArg (fun u => ENNReal.ofReal (discountedAt p u)) hw
    _ = _ :=
      discountedReturnFromStoppedClock P A.X hJ A.rightCont p c τ T hτ hNe hLaw hNever hClock hPass
