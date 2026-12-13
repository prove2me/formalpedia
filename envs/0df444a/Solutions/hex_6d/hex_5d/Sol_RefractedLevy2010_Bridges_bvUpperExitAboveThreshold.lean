-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvUpperExitAboveThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:49:33.549581+00:00
-- url     : https://prove2.me/submissions/76123216-cda8-43cc-9564-674802878726

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_b3.hex_50.Thm_RefractedLevy2010_Bridges_discountedHeightPathSplit
import Theorems.hex_3a.hex_01.Thm_RefractedLevy2010_Bridges_bvAboveShiftedExit
import Theorems.hex_31.hex_5b.Thm_RefractedLevy2010_Bridges_bvRefractedLowerMark
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary
import Theorems.hex_0b.hex_c1.Thm_RefractedLevy2010_Bridges_upperExitPathFunctional

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (p : ℝ → ℝ)
    (hBelow : ∀ y ≤ b, p y = W y/W b*p b)
    (hRestart : ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        (∫ ω in A, Real.exp (-q*(T ω).toReal) *
          (if upper (fun s => U ((T ω).toNNReal+s)) a ω <
            lower (fun s => U ((T ω).toNNReal+s)) 0 ω then
            Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) a ω).toReal) else 0) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      V (x-b)/V (a-b) + (p b/W b)*(w W V δ b x 0 - V (x-b)/V (a-b)*w W V δ b a 0) := by
  letI := X.isProbability
  let T := lower U b
  let H := upper U a
  let L := lower U 0
  let A := {ω | T ω < H ω}
  have hTs : IsStoppingTime 𝓕 T :=
    (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 b).2
  have hHs : IsStoppingTime 𝓕 H :=
    (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
  have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hHm := hHs.measurable.mono hHs.measurableSpace_le le_rfl
  have hA : MeasurableSet[hTs.measurableSpace] A := by
    have he : A = {ω | T ω ≤ H ω} \ {ω | T ω = H ω} := by
      ext ω; change T ω < H ω ↔ T ω ≤ H ω ∧ T ω ≠ H ω; exact lt_iff_le_and_ne
    rw [he]
    exact (hTs.measurableSet_le_stopping_time hHs).diff (hTs.measurableSet_eq_stopping_time hHs)
  have hAm : MeasurableSet A := hTs.measurableSpace_le _ hA
  have hAF (ω : Ω) (hω : ω ∈ A) : T ω < ∞ := lt_of_lt_of_le hω le_top
  let G₁ (ω : Ω) := if H ω < T ω then Real.exp (-q*(H ω).toReal) else 0
  let F (ω : Ω) (s : ℝ≥0) := U ((T ω).toNNReal+s) ω
  let J (ω : Ω) := if upper (fun s => U ((T ω).toNNReal+s)) a ω <
      lower (fun s => U ((T ω).toNNReal+s)) 0 ω then
      Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) a ω).toReal) else 0
  let G₂ (ω : Ω) := if T ω < H ω then Real.exp (-q*(T ω).toReal)*J ω else 0
  have hG₁ : Integrable G₁ P := (integrable_const (1 : ℝ)).mono'
    (((measurable_const.mul hHm.ennreal_toReal).exp).ite (measurableSet_lt hHm hTm)
        measurable_const).aestronglyMeasurable (Eventually.of_forall fun ω => by
      by_cases h : H ω < T ω
      · simpa only [G₁,if_pos h,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le] using
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
      · simp [G₁,h])
  obtain ⟨g,hg,hgb,hge⟩ := Bridges.upperExitPathFunctional q a 0 hq
  have hFm : Measurable F := measurable_pi_lambda _ fun s =>
    hU.2.1.1.comp ((hTm.ennreal_toNNReal.add_const s).prodMk measurable_id)
  have hJe : ∀ ω, J ω = g (0,F ω) := by
    intro ω
    have hr (s : ℝ≥0) : ContinuousWithinAt (F ω) (Ici s) s :=
      (hU.2.1.2.1 ω ((T ω).toNNReal+s)).comp (f := fun t : ℝ≥0 => (T ω).toNNReal+t)
        (continuous_const.add continuous_id).continuousWithinAt
        (fun _ ht => add_le_add_right (mem_Ici.mp ht) _)
    have hh := hge 0 (F ω) hr
    let Z : ℝ≥0 → Unit → ℝ := fun s _ => 0+F ω s
    have hUp : upper Z a () = upper (fun s => U ((T ω).toNNReal+s)) a ω :=
      by simp only [upper,Z,F,zero_add]
    have hLo : lower Z 0 () = lower (fun s => U ((T ω).toNNReal+s)) 0 ω :=
      by simp only [lower,Z,F,zero_add]
    change g (0,F ω) = (if upper Z a () < lower Z 0 () then Real.exp (-q*(upper Z a ()).toReal) else 0) at hh
    rw [hUp,hLo] at hh
    exact hh.symm
  have hJm : Measurable J := by
    rw [show J = fun ω => g ((0 : ℝ),F ω) from funext hJe]
    exact hg.comp ((measurable_const : Measurable (fun _ : Ω => (0 : ℝ))).prodMk hFm)
  have hG₂ : Integrable G₂ P :=
    (integrable_const (1 : ℝ)).mono' ((((measurable_const.mul hTm.ennreal_toReal).exp.mul hJm).ite
        (measurableSet_lt hTm hHm) measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        by_cases ht : T ω < H ω
        · have he : Real.exp (-q*(T ω).toReal) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
          have hN : 0 ≤ J ω := by rw [hJe]; exact (hgb _).1
          rw [show G₂ ω = _ from if_pos ht,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hN)]
          exact mul_le_one₀ he hN (hJe ω ▸ (hgb (0,F ω)).2)
        · simp [G₂,ht])
  have hSplit : exitValue P q H {ω | H ω < L ω} = (∫ ω,G₁ ω ∂P) + ∫ ω,G₂ ω ∂P := by
    unfold exitValue
    rw [← integral_add hG₁ hG₂]
    apply integral_congr_ae
    filter_upwards [hU.2.2] with ω hu
    have h0 : U 0 ω = x := by simpa [X.X_zero] using hu 0
    have HS := Bridges.discountedHeightPathSplit U ω (hU.2.1.2.1 ω) a 0 b q hb hba
      (h0 ▸ hbx) (h0 ▸ hxa)
    dsimp only at HS ⊢
    by_cases hh : H ω < L ω
    · simp only [mem_setOf_eq,if_pos (show H ω < L ω ∧ H ω < ⊤ from ⟨hh,hh.trans_le le_top⟩)]
      simpa only [H,T,L,G₁,G₂,J,if_pos hh] using HS
    · simp only [mem_setOf_eq,if_neg (show ¬ (H ω < L ω ∧ H ω < ⊤) from fun H => hh H.1)]
      simpa only [H,T,L,G₁,G₂,J,if_neg hh] using HS
  have hStart : (∫ ω,G₁ ω ∂P) = V (x-b)/V (a-b) := by
    rw [← Bridges.bvAboveShiftedExit X δ b x hδ hBV U hU q hq V hV a hba hxa]
    unfold exitValue
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    by_cases hh : H ω < T ω
    · have hh' : ω ∈ {ω | upper U a ω < lower U b ω} ∧ upper U a ω < ⊤ :=
        ⟨hh,hh.trans_le le_top⟩
      simp only [G₁,if_pos hh,if_pos hh']; rfl
    · have hh' : ¬ (ω ∈ {ω | upper U a ω < lower U b ω} ∧ upper U a ω < ⊤) :=
        fun he => hh he.1
      simp only [G₁,if_neg hh,if_neg hh']
  have hTail : (∫ ω,G₂ ω ∂P) =
      (p b/W b)*(w W V δ b x 0 - V (x-b)/V (a-b)*w W V δ b a 0) := by
    have he : (∫ ω,G₂ ω ∂P) = ∫ ω in A, Real.exp (-q*(T ω).toReal)*J ω ∂P := by
      rw [← integral_indicator hAm]
      apply integral_congr_ae
      refine Eventually.of_forall fun ω => ?_
      by_cases hh : T ω < H ω <;> simp [G₂,A,hh]
    rw [he]
    change (∫ ω in A, Real.exp (-q*(T ω).toReal)*J ω ∂P) = _
    rw [show (∫ ω in A, Real.exp (-q*(T ω).toReal)*J ω ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P from hRestart T hTs A hA hAF]
    rw [← Bridges.bvRefractedLowerMark X hcomplete δ b q a x hδ hBV hq hb hbx hxa hba W V hW hV U hU,
      ← integral_const_mul,← integral_indicator hAm]
    apply integral_congr_ae
    filter_upwards [hU.2.2] with ω hu
    by_cases hw : ω ∈ A
    · have h0 : U 0 ω = x := by simpa [X.X_zero] using hu 0
      have ht := (Bridges.finiteRuinAtBoundary (fun t ω => U t ω-b) ω
        (fun t => (hU.2.1.2.1 ω t).sub continuousWithinAt_const) (sub_nonneg.mpr (h0 ▸ hbx))
        (T ω).toNNReal (by simpa only [T,lower,sub_neg] using (ENNReal.coe_toNNReal (hAF ω hw).ne).symm)).1
      have hUle : U (T ω).toNNReal ω ≤ b := sub_nonpos.mp ht
      rw [indicator_of_mem hw,hBelow _ hUle,if_pos (show lower U b ω < upper U a ω from hw)]
      ring
    · have hno : ¬ lower U b ω < upper U a ω := hw
      rw [indicator_of_notMem hw,if_neg hno,mul_zero]
  exact hSplit.trans (congrArg₂ (·+·) hStart hTail)
