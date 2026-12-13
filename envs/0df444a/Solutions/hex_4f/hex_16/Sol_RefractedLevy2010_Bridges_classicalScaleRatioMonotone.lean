-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalScaleRatioMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:04:14.089616+00:00
-- url     : https://prove2.me/submissions/42cc5338-b5d4-4be5-a6fa-d6e9ba95e07e

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact
import Theorems.hex_90.hex_6e.Thm_RefractedLevy2010_Bridges_classicalProcessGeometry
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous] (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (h : ℝ) (hh : 0 < h) :
    MonotoneOn (fun x => W x / W (x+h)) (Ici (0 : ℝ)) := by
  classical
  letI := X.isProbability
  intro x hx y hy hxy
  let U := baseProcess X x
  let V := baseProcess X y
  let T := upper U (x+h)
  let L := lower U 0
  let M := lower V 0
  have hT' : upper V (y+h) = T := by
    funext ω
    simp only [T,upper,V,U,baseProcess,add_lt_add_iff_left]
  have hLM (ω : Ω) : L ω ≤ M ω := by
    apply le_iInf
    intro s
    apply le_iInf
    intro hs
    refine (iInf_le _ s).trans (iInf_le _ ⟨hs.1,?_⟩)
    change x + X.X s ω < 0
    have H : y+X.X s ω < 0 := hs.2
    linarith
  have hU := RefractedLevy2010.Bridges.classicalUpperExitExact X hX q hq W hW
    (x+h) (add_pos_of_nonneg_of_pos hx hh) x (le_add_of_nonneg_right hh.le)
  have hV := RefractedLevy2010.Bridges.classicalUpperExitExact X hX q hq W hW
    (y+h) (add_pos_of_nonneg_of_pos hy hh) y (le_add_of_nonneg_right hh.le)
  change exitValue P q T {ω | T ω < L ω} = W x / W (x+h) at hU
  change exitValue P q (upper V (y+h)) {ω | upper V (y+h) ω < M ω} = W y / W (y+h) at hV
  rw [hT'] at hV
  change W x / W (x+h) ≤ W y / W (y+h)
  rw [← hU,← hV]
  obtain ⟨hUa,hUr,_⟩ := RefractedLevy2010.Bridges.classicalProcessGeometry X x
  obtain ⟨hVa,hVr,_⟩ := RefractedLevy2010.Bridges.classicalProcessGeometry X y
  have hTstop := (RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes 𝓕 U hUa hUr (x+h)).1
  have hLstop := (RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes 𝓕 U hUa hUr 0).2
  have hMstop := (RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes 𝓕 V hVa hVr 0).2
  have hTm : Measurable T := hTstop.measurable.mono hTstop.measurableSpace_le le_rfl
  have hLm : Measurable L := hLstop.measurable.mono hLstop.measurableSpace_le le_rfl
  have hMm : Measurable M := hMstop.measurable.mono hMstop.measurableSpace_le le_rfl
  let p (K : Ω → ℝ≥0∞) (ω : Ω) := if T ω < K ω ∧ T ω < ⊤
    then Real.exp (-q*(T ω).toReal) else 0
  have hI (K : Ω → ℝ≥0∞) (hk : Measurable K) : Integrable (p K) P := by
    have hP : Measurable (p K) :=
      (measurable_const.mul hTm.ennreal_toReal).exp.ite
        ((measurableSet_lt hTm hk).inter (measurableSet_lt hTm measurable_const)) measurable_const
    apply (integrable_const (1 : ℝ)).mono hP.aestronglyMeasurable
    refine Eventually.of_forall fun ω => ?_
    by_cases ht : T ω < K ω ∧ T ω < ⊤
    · simp only [p,if_pos ht,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,abs_one]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
    · simp [p,ht]
  have hExp (K : Ω → ℝ≥0∞) : exitValue P q T {ω | T ω<K ω} = ∫ ω,p K ω ∂P := by
    unfold exitValue
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    by_cases h : T ω < K ω ∧ T ω < ⊤ <;> simp [p,h]
  rw [hExp L,hExp M]
  apply integral_mono (hI L hLm) (hI M hMm)
  intro ω
  by_cases h : T ω < L ω ∧ T ω < ⊤
  · have h' : T ω < M ω ∧ T ω < ⊤ := ⟨h.1.trans_le (hLM ω),h.2⟩
    simp [p,h,h']
  · change (if T ω < L ω ∧ T ω < ⊤ then _ else 0) ≤ p M ω
    rw [if_neg h]
    dsimp only [p]
    split <;> positivity
