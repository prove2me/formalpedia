-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_part_exercise_9_1_i_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:22:12.854487+00:00
-- url     : https://prove2.me/submissions/2cafa4d4-d40c-4f23-b77d-569bbce038ac

import Definitions.hex_2b.hex_98.Def_Kyprianou_Ch09_ClockCorrectedProps
import Theorems.hex_47.hex_77.Thm_Kyprianou_Ch09_McKean_sourceProcessNegation
import Theorems.hex_2c.hex_4a.Thm_Kyprianou_Ch09_McKean_sourceActualInfimumMoment
import Theorems.hex_2b.hex_55.Thm_Kyprianou_Ch09_McKean_sourceActualSignedRestart
import Theorems.hex_e7.hex_c7.Thm_Kyprianou_Ch09_McKean_mckeanPathHorizonGeometry
import Theorems.hex_3f.hex_22.Thm_Kyprianou_Ch09_McKean_rawExtendedInfimum
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_a1.hex_13.Thm_Kyprianou_Ch09_McKean_exponentialClockNoFiniteAtoms
import Theorems.hex_e8.hex_9e.Thm_Kyprianou_Ch09_McKean_finiteStopClockNoTie
import Theorems.hex_52.hex_e4.Thm_Kyprianou_Ch09_McKean_sourceWeakExtendedHorizon
import Theorems.hex_01.hex_8a.Thm_Kyprianou_Ch09_McKean_weakLowerHorizonRewardSplit
import Theorems.hex_0a.hex_8a.Thm_Kyprianou_Ch09_McKean_exercise91ClippedRestartReward
import Theorems.hex_d7.hex_b0.Thm_Kyprianou_Ch09_AppellLane_sourceWeakPassageAdmissibleStop
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

theorem solution : Kyprianou.Ch09.exercise9_1_iV2 := by
  intro Ω E _ _ P _ ν _ F X e q hX he hDX m a x ha
  let Y := fun t w => -X t w
  obtain ⟨hY,hDY,hRef,_,_,_⟩ := Kyprianou.Ch09.McKean.sourceProcessNegation P ν F X e q hX hDX
  let M := ν.map e
  obtain ⟨hMP,hMS⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e he hDX.1
  haveI : IsProbabilityMeasure M := hMP
  obtain ⟨J,hJM,hJS⟩ := Kyprianou.Ch09.McKean.rawExtendedInfimum
  let Z := fun p : Ω × WithTop ℝ≥0 => J ((fun t => Y t p.1),p.2)
  let H₀ := fun p : Ω × E => (p.1,e p.2)
  obtain ⟨hMap,hZm,hZ,hRaw,hMeasure⟩ := Kyprianou.Ch09.McKean.sourceActualInfimumMoment
    P ν F Y e q hY he hDY J hJM hJS
  have hH₀ : AEMeasurable H₀ (P.prod ν) := measurable_fst.aemeasurable.prodMk he.comp_snd
  have hMom : (∫ p, Real.exp (Z p) ∂P.prod M) = m := by
    rw [hMeasure]
    unfold killedInfimumMoment m
    apply integral_congr_ae
    filter_upwards [] with p
    congr 1
    exact hRef (e p.2) p.1
  have hJ0 : ∀ᵐ p ∂P.prod M, Z p ≤ 0 := hZ.mono fun _ h => h.2
  have hm : 0 < m := by
    rw [← hMom]
    have hInt : Integrable (fun p => Real.exp (Z p)) (P.prod M) :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_exp.measurable.comp hZm).aestronglyMeasurable
        (hJ0.mono fun p hp => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr hp)
    exact (integral_pos_iff_support_of_nonneg (fun p => (Real.exp_pos (Z p)).le) hInt).mpr
      (by simp [Function.support, (Real.exp_pos _).ne'])
  let g := fun y : ℝ => 1 - Real.exp (min y (-a)) / m
  obtain ⟨hGm,hGb,hCol⟩ := Kyprianou.Ch09.McKean.exercise91ClippedRestartReward (P.prod M)
    Z hZm.aemeasurable hJ0 a m hm hMom
  let τ := firstWeakAbove (fun t ξ => x + X t ξ) a
  have hτEq : τ = firstWeakAbove X (a-x) := by
    funext w
    unfold τ firstWeakAbove
    congr 1
    ext p
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s,by linarith,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s,by linarith,rfl⟩
  have hτ : AdmissibleStop F τ := hτEq ▸
    Kyprianou.Ch09.AppellLane.sourceWeakPassageAdmissibleStop P F X hX _
  have hST : IsStoppingTime F τ := hτ
  have hτM : Measurable τ := hST.measurable.mono hST.measurableSpace_le le_rfl
  have hTie := Kyprianou.Ch09.McKean.finiteStopClockNoTie P M τ hτM
    (Kyprianou.Ch09.McKean.exponentialClockNoFiniteAtoms M q hMS)
  have hWeak := Kyprianou.Ch09.McKean.sourceWeakExtendedHorizon P ν F X e q (a-x) hX he hDX
  have hAlive : ∀ᵐ p ∂P.prod M, a ≤ x + pathSupAt X p.2 p.1 ↔ τ p.1 < p.2 := by
    filter_upwards [hTie,hWeak] with p ht hw
    rw [hτEq] at ht ⊢
    exact (show a ≤ x + pathSupAt X p.2 p.1 ↔ a-x ≤ pathSupAt X p.2 p.1 from
      ⟨fun h => by linarith, fun h => by linarith⟩).trans (hw ht)
  let L := fun p : Ω × WithTop ℝ≥0 => if -x + Z p ≤ -a then g (-x + Z p) else 0
  have hLm : Measurable L :=
    (hGm.comp (measurable_const.add hZm)).ite
      (measurableSet_le (measurable_const.add hZm) measurable_const) measurable_const
  let H := fun p : ((ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) × WithTop ℝ≥0 =>
    g (-x + p.1.1.2 + J (p.1.2,p.2))
  have hHm : Measurable H := hGm.comp
    ((measurable_const.add (measurable_snd.comp (measurable_fst.comp measurable_fst))).add
      (hJM.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  let T := fun w => (τ w).untopD (0 : ℝ≥0)
  let W := fun w t => Y (T w+t) w - Y (T w) w
  let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
  let A := fun p => C.indicator (fun r => H (((T r.1,Y (T r.1) r.1),W r.1),
    r.2-(T r.1 : WithTop ℝ≥0))) p
  have hRestart := Kyprianou.Ch09.McKean.sourceActualSignedRestart P ν F Y hY e q he hDY.1
    τ hτ H hHm _ (fun p => hGb _)
  have hR := Kyprianou.Ch09.McKean.mckeanPathHorizonGeometry P ν F Y e q hY he hDY
  have hA : A =ᵐ[P.prod M] L := by
    filter_upwards [hR,hAlive,hZ] with p hp hPa hZp
    change Z p = pathInfAt Y p.2 p.1 ∧ Z p ≤ 0 at hZp
    let f := fun u => -x + Y u p.1
    let S := {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ p.2}
    have h0 : (0 : ℝ≥0) ∈ S := (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ p.2 from bot_le)
    have hne : ((fun t => Y t p.1) '' S).Nonempty := ⟨Y 0 p.1,0,h0,rfl⟩
    have hF : BddBelow (f '' S) := by
      obtain ⟨b,hb⟩ := hp.2.2.2.2
      refine ⟨-x+b,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact add_le_add_right (hb ⟨t,ht,rfl⟩) _
    have hf (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t := continuousWithinAt_const.add (hp.2.1 t)
    have hFc (d : ℝ≥0) : BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ d ∧ y = f t} := by
      obtain ⟨b,hb⟩ := hp.2.2.1 d
      refine ⟨-x+b,?_⟩
      rintro y ⟨t,ht,rfl⟩
      exact add_le_add_right (hb ⟨t,ht,rfl⟩) _
    have hInf : -x + Z p = sInf (f '' S) := by
      rw [hZp.1, show f '' S = (OrderIso.addLeft (-x)) '' ((fun t => Y t p.1) '' S) by
        rw [← image_image]; rfl]
      exact (OrderIso.addLeft (-x)).map_csInf' hne hp.2.2.2.2
    have hLower : sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, f t ≤ -a ∧ u = (t : WithTop ℝ≥0)} =
        τ p.1 := by
      unfold τ firstWeakAbove
      congr 1
      ext u
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,by change -x + -X t p.1 ≤ -a at ht; linarith,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,by change -x + -X t p.1 ≤ -a; linarith,rfl⟩
    have hIff : sInf (f '' S) ≤ -a ↔ τ p.1 < p.2 := by
      rw [← hInf, hZp.1, hRef p.2 p.1, ← neg_add]
      exact neg_le_neg_iff.trans hPa
    have hw : (fun u => f (T p.1+u)-f (T p.1)) = W p.1 := by
      funext u
      dsimp only [f,W]
      ring
    have hh := Kyprianou.Ch09.McKean.weakLowerHorizonRewardSplit J hJS f (-a) p.2 g hf hFc hF
    simp only [hLower] at hh
    have hh' := hh hIff
    change _ = (if τ p.1 < p.2 then g (f (T p.1) + J
      ((fun u => f (T p.1+u)-f (T p.1)),p.2-(T p.1 : WithTop ℝ≥0))) else 0) at hh'
    rw [hw, ← hInf] at hh'
    simpa only [A,C,indicator,mem_setOf_eq,H,f,L] using hh'.symm
  have hLift : (∫ p, L p ∂P.prod M) =
      ∫ p : Ω × E, if a ≤ x + pathSupAt X (e p.2) p.1 then
        1 - Real.exp (-(x + pathSupAt X (e p.2) p.1)) / m else 0 ∂P.prod ν := by
    rw [← hMap, integral_map hH₀ hLm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hRaw] with p hp
    have hEq : -x + Z (H₀ p) = -(x + pathSupAt X (e p.2) p.1) := by
      change Z (H₀ p) = pathInfAt Y (e p.2) p.1 at hp
      rw [hp,hRef]; ring
    simp only [L,hEq,neg_le_neg_iff]
    split_ifs with hz
    · simp only [g,min_eq_left (neg_le_neg hz)]
    · rfl
  have hIntStop : (∫ w, match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q*(t : ℝ)) * (1-Real.exp (-(x+X t w))) ∂P) =
      ∫ w, Real.exp (-q*(T w : ℝ)) *
        (∫ p, H (((T w,Y (T w) w),fun s => Y s p.1),p.2) ∂P.prod M)
        ∂P.restrict {w | τ w ≠ ⊤} := by
    have hs : MeasurableSet {w | τ w ≠ ⊤} :=
      ((measurableSet_singleton _).preimage hτM).compl
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hX.1.cadlag_ae] with w hw
    induction ht : τ w using WithTop.recTopCoe with
    | top => simp [indicator,ht]
    | coe t =>
      have hContact := Kyprianou.Ch09.AppellLane.finiteWeakContact (fun s => x+X s w) a t
        (continuousWithinAt_const.add (hw t).1) ht
      have hT : T w = t := by simp only [T,ht,WithTop.untopD_coe]
      simp only [indicator_of_mem (show w ∈ {w | τ w ≠ ⊤} from ht.trans_ne WithTop.coe_ne_top),hT]
      change _ = Real.exp (-q * (t : ℝ)) * (∫ p, g (-x + -X t w + Z p) ∂P.prod M)
      rw [← neg_add, hCol _ hContact]
  exact hIntStop.trans ((hRestart.symm.trans (integral_congr_ae hA)).trans hLift)
