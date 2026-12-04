-- Prove2me | solution 1 for jointStoppedLawGivesIndependentSurvivingHeightPrefixMeasureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:09:21.306072+00:00
-- url     : https://prove2.me/submissions/801d0561-0359-460e-9b5a-362cd0a1558b

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (D : Ω → WithTop NNReal) (E : Γ → WithTop NNReal)
    (A : Ω → NNReal → WithTop NNReal × WithTop NNReal)
    (Z : NNReal → Γ → NNReal × NNReal)
    (hD : Measurable D) (hA : Measurable A) (hE : Measurable E)
    (hZ : ∀ t, Measurable (Z t))
    (hInd : IndepFun E (fun w t => Z t w) Q)
    (hLaw : let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
          if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal))
          else (⊤,⊤)
      P.map (fun w => (D w,A w)) = Q.map (fun w => (E w,B w)))
    (T : NNReal) :
    (P.restrict (D ⁻¹' Ioi (T:WithTop NNReal))).map
      (fun w t => (((A w (min t T)).2.untopD 0 : NNReal):ℝ)) =
        Q (E ⁻¹' Ioi (T:WithTop NNReal)) •
          Q.map (fun w t => ((Z (min t T) w).2:ℝ)) := by
  classical
  let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal))
    else (⊤,⊤)
  let V (p : NNReal → WithTop NNReal × WithTop NNReal) (t : NNReal) :=
    (((p (min t T)).2.untopD 0 : NNReal):ℝ)
  let F (p : NNReal → NNReal × NNReal) (t : NNReal) := ((p (min t T)).2:ℝ)
  let S := Ioi (T:WithTop NNReal)
  have hS : MeasurableSet S := measurableSet_Ioi
  have hB : Measurable B := by
    apply measurable_pi_lambda
    intro u
    exact Measurable.ite (hE measurableSet_Ioi)
      ((WithTop.measurable_coe.comp (hZ u).fst).prodMk
        (WithTop.measurable_coe.comp (hZ u).snd)) measurable_const
  have hV : Measurable V := by
    apply measurable_pi_lambda
    intro t
    exact NNReal.continuous_coe.measurable.comp
      ((WithTop.measurable_untopD 0).comp (measurable_pi_apply _).snd)
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro t
    exact NNReal.continuous_coe.measurable.comp (measurable_pi_apply _).snd
  have hPath : Measurable (fun (w : Γ) (t : NNReal) => Z t w) :=
    measurable_pi_lambda _ hZ
  have hAlive (w : Γ) (hw : E w ∈ S) :
      V (B w) = F (fun t => Z t w) := by
    funext t
    have hle : ((min t T:NNReal):WithTop NNReal) ≤ (T:WithTop NNReal) := by
      exact_mod_cast min_le_right t T
    have hb : ((min t T:NNReal):WithTop NNReal) < E w := hle.trans_lt hw
    simp only [V,F,B,if_pos hb,WithTop.untopD_coe]
  dsimp only at hLaw
  change P.map (fun w => (D w,A w)) = Q.map (fun w => (E w,B w)) at hLaw
  ext C hC
  have hJ : MeasurableSet (S ×ˢ (V ⁻¹' C)) := hS.prod (hV hC)
  have hm := congrArg (fun μ : Measure (WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal)) =>
    μ (S ×ˢ (V ⁻¹' C))) hLaw
  rw [Measure.map_apply (hD.prodMk hA) hJ,
    Measure.map_apply (hE.prodMk hB) hJ] at hm
  have hPre :
      (fun w => (E w,B w)) ⁻¹' (S ×ˢ (V ⁻¹' C)) =
        E ⁻¹' S ∩ (fun w t => Z t w) ⁻¹' (F ⁻¹' C) := by
    ext w
    change (E w ∈ S ∧ V (B w) ∈ C) ↔ (E w ∈ S ∧ F (fun t => Z t w) ∈ C)
    constructor <;> rintro ⟨hw,h⟩ <;> refine ⟨hw,?_⟩
    · simpa only [← hAlive w hw] using h
    · simpa only [hAlive w hw] using h
  rw [hPre] at hm
  change (P.restrict (D ⁻¹' S)).map (V ∘ A) C =
    (Q (E ⁻¹' S) • Q.map (F ∘ fun w t => Z t w)) C
  rw [Measure.map_apply (hV.comp hA) hC,Measure.restrict_apply' (hD hS),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply (hF.comp hPath) hC]
  have ho := hInd.measure_inter_preimage_eq_mul S (F ⁻¹' C) hS (hF hC)
  calc
    _ = P ((fun w => (D w,A w)) ⁻¹' (S ×ˢ (V ⁻¹' C))) := by
      congr 1
      ext w
      exact and_comm
    _ = _ := hm.trans ho
