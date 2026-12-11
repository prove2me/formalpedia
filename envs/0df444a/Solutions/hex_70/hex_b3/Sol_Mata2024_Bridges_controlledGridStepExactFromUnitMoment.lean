-- Prove2me | solution 1 for Mata2024.Bridges.controlledGridStepExactFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:17.014233+00:00
-- url     : https://prove2.me/submissions/760104d6-0e7f-4009-a58c-e1650732d088

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_fe.hex_11.Thm_Noba2021_Bridges_levyIncrementIndependentOfPast
import Theorems.hex_f7.hex_2c.Thm_Mata2024_Bridges_levyIncrementGridMeanFromUnitMoment
import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_f1.hex_8e.Thm_Noba2021_Bridges_independentAdditiveTransition
import Theorems.hex_34.hex_47.Thm_Noba2021_Bridges_lipschitzAdditiveTransition
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0 ≤ q) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (s d : ℝ≥0) :
    let U := reserve M x π
    let l (ω : Ω) := π.L (s+d) ω-π.L s ω
    let r (ω : Ω) := π.R (s+d) ω-π.R s ω
    let E (ω : Ω) := w (U (s+d) ω)-w (U (s+d) ω+l ω-r ω)+l ω-β*r ω
    Integrable E P ∧
      (∫ ω, w (U (s+d) ω) ∂P)+(∫ ω, l ω ∂P)-β*(∫ ω, r ω ∂P) =
        (∫ ω, ∫ z, w (U s ω+M.X d z) ∂P ∂P)+(∫ ω, E ω ∂P) := by
  dsimp only
  let U := reserve M x π
  let Z (ω : Ω) := M.X (s+d) ω-M.X s ω
  let l (ω : Ω) := π.L (s+d) ω-π.L s ω
  let r (ω : Ω) := π.R (s+d) ω-π.R s ω
  let E (ω : Ω) := w (U (s+d) ω)-w (U (s+d) ω+l ω-r ω)+l ω-β*r ω
  have hb (v : ℝ) : |w v| ≤ |w 0|+(L:ℝ)*|v| := by
    have H := hw.norm_sub_le v 0
    simp only [Real.norm_eq_abs,sub_zero] at H
    exact (abs_sub_abs_le_abs_sub (w v) (w 0)).trans H |> (fun h => by linarith)
  have hin (t : ℝ≥0) := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment M hM q x hq π hπ t
  have hU (t : ℝ≥0) : Measurable[F t] (U t) :=
    ((measurable_const.add (M.adapted t)).sub (hπ.1.1 t)).add (hπ.1.2.1 t)
  have hUm (t : ℝ≥0) : Measurable (U t) := (hU t).mono (F.le t) le_rfl
  have hzM : Measurable Z :=
    (((M.adapted _).mono (F.le _) le_rfl).sub ((M.adapted _).mono (F.le _) le_rfl))
  have hzI : Integrable Z P := (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM (s+d)).sub
    (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM s)
  have hInd := Noba2021.Bridges.levyIncrementIndependentOfPast M s d (U s) (hU s)
  have hJu : Integrable (fun ω => w (U (s+d) ω)) P :=
    (Noba2021.Bridges.lipschitzAdditiveTransition P (U (s+d)) (hin (s+d)).2.2 w L hw).1 0 |>.congr
      (Eventually.of_forall (fun _ => by simp))
  have hJi : Integrable (fun ω => w (U s ω+Z ω)) P :=
    (Noba2021.Bridges.lipschitzAdditiveTransition P (fun ω => U s ω+Z ω)
      ((hin s).2.2.add hzI) w L hw).1 0 |>.congr (Eventually.of_forall (fun _ => by simp))
  have hL : Integrable l P := (hin (s+d)).1.sub (hin s).1
  have hR : Integrable r P := (hin (s+d)).2.1.sub (hin s).2.1
  have hF (ω : Ω) : U (s+d) ω+l ω-r ω=U s ω+Z ω := by unfold U reserve l r Z; ring
  have hE : E=(fun ω => w (U (s+d) ω)-w (U s ω+Z ω)+l ω-β*r ω) :=
    funext (fun ω => by unfold E; rw [hF])
  have hE' : Integrable E P := hE.symm ▸ ((hJu.sub hJi).add hL).sub (hR.const_mul β)
  have hTrans := Noba2021.Bridges.independentAdditiveTransition P (U s) Z (hUm s) hzM (hin s).2.2 hzI hInd
    w hw.continuous.measurable (|w 0|) (L:ℝ) L.coe_nonneg hb
  have hStat : P.map Z=P.map (M.X d) := (Mata2024.Bridges.levyIncrementGridMeanFromUnitMoment M hM).1 s d
  have heqI (y : ℝ) : (∫ z, w (y+Z z) ∂P) = ∫ z, w (y+M.X d z) ∂P := by
    have hm : Continuous (fun z : ℝ => w (y+z)) := hw.continuous.comp (continuous_const.add continuous_id)
    exact (integral_map hzM.aemeasurable hm.measurable.aestronglyMeasurable).symm.trans
      ((congrArg (fun μ : Measure ℝ => ∫ z, w (y+z) ∂μ) hStat).trans
        (integral_map ((M.adapted d).mono (F.le d) le_rfl).aemeasurable hm.measurable.aestronglyMeasurable))
  simp_rw [heqI] at hTrans
  refine ⟨hE',?_⟩
  change (∫ ω, w (U (s+d) ω) ∂P)+(∫ ω, l ω ∂P)-β*(∫ ω, r ω ∂P) =
        (∫ ω, ∫ z, w (U s ω+M.X d z) ∂P ∂P)+(∫ ω, E ω ∂P)
  have H := integral_sub ((hJu.sub hJi).add hL) (hR.const_mul β)
  have H' := integral_add (hJu.sub hJi) hL
  have H'' := integral_sub hJu hJi
  simp only [Pi.sub_apply,Pi.add_apply] at H H' H''
  rw [hE,H,H',H'',integral_const_mul,← hTrans]
  ring
