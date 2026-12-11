-- Prove2me | solution 1 for Mata2024.Bridges.admissibleVerificationSourceStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:41:27.861357+00:00
-- url     : https://prove2.me/submissions/6576a4a0-e198-4fd5-a6cd-302039ffb751

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_fe.hex_11.Thm_Noba2021_Bridges_levyIncrementIndependentOfPast
import Theorems.hex_f7.hex_2c.Thm_Mata2024_Bridges_levyIncrementGridMeanFromUnitMoment
import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_f1.hex_8e.Thm_Noba2021_Bridges_independentAdditiveTransition
import Theorems.hex_34.hex_47.Thm_Noba2021_Bridges_lipschitzAdditiveTransition
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hs : Slopes w β) (s d : ℝ≥0) (E : ℝ)
    (p : ℝ → ℝ) (hp : Integrable (fun ω => p (reserve M x π s ω)) P)
    (hStep : ∀ y ≥ 0, (∫ ω, w (y+M.X d ω) ∂P) ≤
      Real.exp (q*(d:ℝ))*(w y+E-(d:ℝ)*p y)) :
    let U := reserve M x π;
    let B (t : ℝ≥0) := Real.exp (-q*(t:ℝ));
    B (s+d)*((∫ ω, w (U (s+d) ω) ∂P) + (∫ ω, π.L (s+d) ω-π.L s ω ∂P) -
       β*(∫ ω, π.R (s+d) ω-π.R s ω ∂P)) ≤ B s*((∫ ω, w (U s ω) ∂P)+E-(d:ℝ)*(∫ ω, p (U s ω) ∂P)) := by
  dsimp only
  let U := reserve M x π
  let Z (ω : Ω) := M.X (s+d) ω-M.X s ω
  let J (ω : Ω) := π.L (s+d) ω-π.L s ω
  let K (ω : Ω) := π.R (s+d) ω-π.R s ω
  have H := Noba2021.Bridges.controlSlopeConsequences w β hβ hs
  let βn : ℝ≥0 := ⟨β,hβ⟩
  have hLip : LipschitzWith βn w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |w x - w y| ≤ β * |x-y|
    exact H.1 x y
  have hin (t : ℝ≥0) := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment M hM q x hq π hπ t
  have hU (t : ℝ≥0) : Measurable[F t] (U t) :=
    ((measurable_const.add (M.adapted t)).sub (hπ.1.1 t)).add (hπ.1.2.1 t)
  have hUm (t : ℝ≥0) : Measurable (U t) := (hU t).mono (F.le t) le_rfl
  have hzM : Measurable Z :=
    (((M.adapted _).mono (F.le _) le_rfl).sub ((M.adapted _).mono (F.le _) le_rfl))
  have hzI : Integrable Z P := (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM (s+d)).sub
    (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM s)
  have hInd := Noba2021.Bridges.levyIncrementIndependentOfPast M s d (U s) (hU s)
  have hb (v : ℝ) : |w v| ≤ |w 0|+β*|v| := by
    have hh := abs_add_le (w v-w 0) (w 0)
    rw [sub_add_cancel] at hh
    have H := H.1 v 0
    rw [sub_zero] at H
    linarith
  have hii (Y : Ω → ℝ) (hY : Integrable Y P) : Integrable (fun ω => w (Y ω)) P :=
    ((integrable_const (|w 0|)).add (hY.abs.const_mul β)).mono'
      (hLip.continuous.measurable.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        change ‖w (Y ω)‖ ≤ |w 0|+β*|Y ω|
        simpa only [Real.norm_eq_abs] using hb (Y ω)))
  have htNext := hii (U (s+d)) (hin (s+d)).2.2
  have htPrev := hii (U s) (hin s).2.2
  have htPlus := hii (fun ω => U s ω+Z ω) ((hin s).2.2.add hzI)
  have hJ : Integrable J P := (hin (s+d)).1.sub (hin s).1
  have hK : Integrable K P := (hin (s+d)).2.1.sub (hin s).2.1
  have hPath : ∀ᵐ ω ∂P, w (U (s+d) ω)+J ω-β*K ω ≤ w (U s ω+Z ω) := by
    filter_upwards [hπ.1.2.2] with ω ho
    have hJ₀ : 0 ≤ J ω := sub_nonneg.mpr (ho.1 le_self_add)
    have hK₀ : 0 ≤ K ω := sub_nonneg.mpr (ho.2.1 le_self_add)
    have he : U (s+d) ω = U s ω+Z ω-J ω+K ω := by unfold U reserve Z J K; ring
    rw [he]
    linarith [H.2.1 (U s ω+Z ω) (J ω) (K ω) hJ₀ hK₀]
  have hCon := integral_mono_ae ((htNext.add hJ).sub (hK.const_mul β)) htPlus hPath
  change (∫ ω, w (U (s+d) ω)+J ω-β*K ω ∂P) ≤ (∫ ω, w (U s ω+Z ω) ∂P) at hCon
  have hSum : Integrable (fun ω => w (U (s+d) ω)+J ω) P := htNext.add hJ
  rw [integral_sub hSum (hK.const_mul β),integral_add htNext hJ,integral_const_mul] at hCon
  have hTrans := Noba2021.Bridges.independentAdditiveTransition P (U s) Z (hUm s) hzM (hin s).2.2 hzI hInd
    w hLip.continuous.measurable (|w 0|) β hβ hb
  have heq : P.map Z = P.map (M.X d) := (Mata2024.Bridges.levyIncrementGridMeanFromUnitMoment M hM).1 s d
  have heqI (y : ℝ) : (∫ z, w (y+Z z) ∂P) = ∫ z, w (y+M.X d z) ∂P := by
    have hm : Continuous (fun z : ℝ => w (y+z)) := hLip.continuous.comp (continuous_const.add continuous_id)
    exact (integral_map hzM.aemeasurable hm.measurable.aestronglyMeasurable).symm.trans
      ((congrArg (fun μ : Measure ℝ => ∫ z, w (y+z) ∂μ) heq).trans
        (integral_map ((M.adapted d).mono (F.le d) le_rfl).aemeasurable hm.measurable.aestronglyMeasurable))
  simp_rw [heqI] at hTrans
  let Ψ (y : ℝ) := ∫ z, w (y+M.X d z) ∂P
  have hΨ := (Noba2021.Bridges.lipschitzAdditiveTransition P (M.X d)
    (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM d) w βn hLip).2
  have hΨI : Integrable (fun ω => Ψ (U s ω)) P := by
    have H := (LipschitzWith.of_dist_le_mul (K:=βn) (fun x y => hΨ.dist_le_mul x y)).continuous
    refine ((integrable_const |Ψ 0|).add ((hin s).2.2.abs.const_mul β)).mono'
      (H.measurable.comp (hUm s)).aestronglyMeasurable ?_
    refine Eventually.of_forall (fun ω => ?_)
    change ‖Ψ (U s ω)‖ ≤ |Ψ 0|+β*|U s ω|
    have hb := hΨ.dist_le_mul (U s ω) 0
    rw [Real.dist_eq,Real.dist_eq,sub_zero] at hb
    change |Ψ (U s ω)-Ψ 0| ≤ β*|U s ω| at hb
    rw [Real.norm_eq_abs]
    have hT := abs_add_le (Ψ (U s ω)-Ψ 0) (Ψ 0)
    rw [sub_add_cancel] at hT
    linarith
  have hpI : Integrable (fun ω => p (U s ω)) P := hp
  have hSum' : Integrable (fun ω => w (U s ω)+E) P := htPrev.add (integrable_const E)
  have hc : Integrable (fun ω => w (U s ω)+E-(d:ℝ)*p (U s ω)) P := hSum'.sub (hpI.const_mul _)
  have hsI := integral_mono_ae hΨI (hc.const_mul (Real.exp (q*(d:ℝ))))
    ((hπ.2.1).mono (fun ω ho => hStep (U s ω) (ho s)))
  change (∫ ω, Ψ (U s ω) ∂P) ≤ (∫ ω, Real.exp (q*(d:ℝ))*(w (U s ω)+E-(d:ℝ)*p (U s ω)) ∂P) at hsI
  rw [integral_const_mul,integral_sub hSum' (hpI.const_mul _),
    integral_add htPrev (integrable_const E),integral_const_mul,integral_const,probReal_univ,one_smul] at hsI
  have hLast := hCon.trans (hTrans.trans_le hsI)
  have hD : Real.exp (-q*((s+d:ℝ≥0):ℝ))*Real.exp (q*(d:ℝ)) = Real.exp (-q*(s:ℝ)) := by
    rw [← Real.exp_add,NNReal.coe_add]
    congr 1
    ring
  have ho := mul_le_mul_of_nonneg_left hLast (Real.exp_pos (-q*((s+d:ℝ≥0):ℝ))).le
  rwa [← mul_assoc,hD] at ho
