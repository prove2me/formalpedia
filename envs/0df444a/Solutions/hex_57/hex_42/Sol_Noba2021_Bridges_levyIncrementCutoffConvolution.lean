-- Prove2me | solution 1 for Noba2021.Bridges.levyIncrementCutoffConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:15:14.888065+00:00
-- url     : https://prove2.me/submissions/9c1edc7c-59fa-4ec3-a224-9c063ad4c435

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Theorems.hex_b0.hex_e0.Thm_Noba2021_Bridges_compensatedExponentCutoffSplit
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Theorems.hex_47.hex_8f.Thm_Noba2021_Bridges_smallCompensatedIncrementLaw
import Theorems.hex_7c.hex_16.Thm_Noba2021_Bridges_finiteJumpTimeLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (η : ℝ) (hη : 0 < η) (hη₁ : η≤1) (t : ℝ≥0) :
    let S := {z : ℝ | |z|<η}
    let A := {z : ℝ | η≤|z|}
    let c (z : ℝ) := if |z|<1 then z else 0
    ∃ J N : Measure ℝ, IsProbabilityMeasure J ∧ IsProbabilityMeasure N ∧
      Integrable (fun z : ℝ => z) N ∧ (∫ z, z ∂N)=0 ∧
      Integrable (fun z : ℝ => z^2) N ∧
      (∀ ξ : ℝ, charFun J ξ =
        Complex.exp ((↑(t:ℝ):ℂ)*(∫ z in A, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂M.ν))) ∧
      (∀ ξ : ℝ, charFun N ξ =
        Complex.exp ((↑(t:ℝ):ℂ)*(∫ z in S, levyCompensatedIntegrand ξ z ∂M.ν))) ∧
      P.map (M.X t) =
        (gaussianReal ((t:ℝ)*(M.γ-(∫ z in A, c z ∂M.ν))) (t*M.σ2) ∗ J) ∗ N := by
  dsimp only
  let S := {z : ℝ | |z|<η}
  let A := {z : ℝ | η≤|z|}
  let c (z : ℝ) := if |z|<1 then z else 0
  let ν := M.ν
  have hν : IsLevyMeasure ν := ⟨M.triplet.1,M.triplet.2.1⟩
  letI : IsFiniteMeasure (ν.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hν.measure_setOf_abs_ge_lt_top hη⟩
  obtain ⟨hνS,hS,_⟩ := Noba2021.Bridges.restrictedLevyMeasureCutoff ν hν η hη₁
  obtain ⟨Ω',mΩ',Q,hQ,X,_,hX,hNX⟩ :=
    Noba2021.Bridges.smallCompensatedIncrementLaw (ν.restrict S) hνS hS
  obtain ⟨J,hJ,hEJ⟩ := Noba2021.Bridges.finiteJumpTimeLaw (ν.restrict A) t
  letI : MeasurableSpace Ω' := mΩ'
  letI : IsProbabilityMeasure Q := hQ
  let N := Q.map (X t)
  have hXm : Measurable (X t) := (hX t).1
  letI : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map hXm.aemeasurable
  have hI : Integrable (fun z : ℝ => z) N :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hXm.aemeasurable).mpr (hX t).2.1
  have hI₂ : Integrable (fun z : ℝ => z^2) N :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hXm.aemeasurable).mpr (hX t).2.2.1
  have hNE : ∫ z, z ∂N=0 := by
    change (∫ z, id z ∂Q.map (X t)) = 0
    rw [integral_map hXm.aemeasurable measurable_id.aestronglyMeasurable]
    exact (hX t).2.2.2
  have hM : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  let I := ∫ z in A, c z ∂ν
  let G := gaussianReal ((t:ℝ)*(M.γ-I)) (t*M.σ2)
  letI : IsProbabilityMeasure J := hJ
  letI : IsProbabilityMeasure (P.map (M.X t)) := Measure.isProbabilityMeasure_map hM.aemeasurable
  refine ⟨J,N,hJ,inferInstance,hI,hNE,hI₂,hEJ,hNX t,?_⟩
  change P.map (M.X t) = (G ∗ J) ∗ N
  apply Measure.ext_of_charFun
  funext ξ
  have hmom := M.triplet.2.2.2 t ξ
  have hInput : (fun r : ℝ => Complex.exp ((ξ:ℂ)*(r:ℂ)*Complex.I)) ∘ M.X t =
      (fun ω : Ω => Complex.exp (Complex.I*(↑(ξ*M.X t ω):ℂ))) := by
    funext ω
    change Complex.exp ((ξ:ℂ)*(M.X t ω:ℂ)*Complex.I) = _
    congr 1
    push_cast
    ring
  have hJump : (fun z : ℝ => Complex.exp (Complex.I*(↑(ξ*z):ℂ))-1-
      (if |z|<1 then Complex.I*(↑(ξ*z):ℂ) else 0))=levyCompensatedIntegrand ξ := by
    funext z
    unfold levyCompensatedIntegrand
    have H : Complex.I*(↑(ξ*z):ℂ)=(z:ℂ)*(ξ:ℂ)*Complex.I := by push_cast; ring
    rw [H]
    split_ifs <;> simp
  have hx : charFun (P.map (M.X t)) ξ =
      Complex.exp ((↑(t:ℝ):ℂ)*
        ((ξ:ℂ)*Complex.I*(M.γ:ℂ)-(↑((M.σ2:ℝ)*ξ^2/(2:ℝ):ℝ):ℂ)+
           ∫ z, levyCompensatedIntegrand ξ z ∂ν)) := by
    rw [charFun_apply_real]
    have hMe : AEStronglyMeasurable (fun r : ℝ =>
      Complex.exp ((ξ:ℂ)*(r:ℂ)*Complex.I)) (P.map (M.X t)) := by fun_prop
    rw [integral_map hM.aemeasurable hMe]
    change (∫ ω, ((fun r : ℝ => Complex.exp ((ξ:ℂ)*(r:ℂ)*Complex.I)) ∘ M.X t) ω ∂P)=_
    rw [hInput,hmom,hJump]
    congr 1
    push_cast
    ring
  have h := Noba2021.Bridges.compensatedExponentCutoffSplit ν hν ξ η hη
  dsimp only at h
  have hc : (fun z : ℝ => if |z| < 1 then (z:ℂ) else 0) = fun z => (c z:ℂ) := by
    funext z; unfold c; split_ifs <;> simp
  rw [hc,integral_complex_ofReal] at h
  change _ = _ + _ - (ξ:ℂ)*Complex.I*(I:ℂ) at h
  rw [hx,charFun_conv,charFun_conv,hEJ,hNX t]
  unfold G
  rw [charFun_gaussianReal,← Complex.exp_add,← Complex.exp_add,h]
  congr 1
  push_cast
  simp only [A,S]
  ring
