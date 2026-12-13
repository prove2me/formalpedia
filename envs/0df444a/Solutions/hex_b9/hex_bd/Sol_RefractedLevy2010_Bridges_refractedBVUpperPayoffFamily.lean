-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedBVUpperPayoffFamily
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:45:37.554298+00:00
-- url     : https://prove2.me/submissions/c0247c4b-3b8c-43f6-9f2f-383cf1901279
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_11.hex_6c.Thm_RefractedLevy2010_Bridges_refractedBVPathValueMarkov
import Theorems.hex_0b.hex_c1.Thm_RefractedLevy2010_Bridges_upperExitPathFunctional

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q) :
    ∃ p : ℝ → ℝ, Measurable p ∧
      (∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
        p x = exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω}) ∧
      ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        (∫ ω in A, Real.exp (-q*(T ω).toReal) *
          (if upper (fun s => U ((T ω).toNNReal+s)) a ω <
            lower (fun s => U ((T ω).toNNReal+s)) 0 ω then
            Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) a ω).toReal) else 0) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P := by
  obtain ⟨G,hG,hGb,hGe⟩ := Bridges.upperExitPathFunctional q a 0 hq
  let F (p : ℝ≥0 → ℝ) := G (0,p)
  have hF : Measurable F := hG.comp (measurable_const.prodMk measurable_id)
  have hFb (p : ℝ≥0 → ℝ) : ‖F p‖ ≤ 1 := by
    simpa only [F,Real.norm_eq_abs,abs_of_nonneg (hGb (0,p)).1] using (hGb (0,p)).2
  obtain ⟨p,hp,hInitial,hRestart⟩ := Bridges.refractedBVPathValueMarkov X δ b hδ hBV F hF hFb
  refine ⟨p,hp,?_,?_⟩
  · intro x U hU
    rw [hInitial x U hU]
    unfold exitValue
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    have ht := hGe 0 (fun s => U s ω) (hU.2.1.2.1 ω)
    dsimp only at ht
    change F (fun s => U s ω) = _
    rw [show F (fun s => U s ω) =
        (if upper U a ω < lower U 0 ω then Real.exp (-q*(upper U a ω).toReal) else 0) from by
      let Z : ℝ≥0 → Unit → ℝ := fun t _ => 0+U t ω
      have hUp : upper Z a () = upper U a ω := by simp only [upper,Z,zero_add]
      have hLo : lower Z 0 () = lower U 0 ω := by simp only [lower,Z,zero_add]
      change F (fun s => U s ω) =
        (if upper Z a () < lower Z 0 () then Real.exp (-q*(upper Z a ()).toReal) else 0) at ht
      rw [hUp,hLo] at ht
      by_cases hh : upper U a ω < lower U 0 ω
      · rw [if_pos hh] at ht ⊢
        exact ht
      · rw [if_neg hh] at ht ⊢
        exact ht]
    by_cases h : upper U a ω < lower U 0 ω
    · simp [h,h.trans_le le_top]
    · simp [h]
  · intro x U hU T hT A hA hAfin
    rw [← hRestart x U hU T hT A hA hAfin q hq]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    have hR (s : ℝ≥0) : ContinuousWithinAt (fun t => U ((T ω).toNNReal+t) ω) (Ici s) s :=
      (hU.2.1.2.1 ω ((T ω).toNNReal+s)).comp (f := fun t => (T ω).toNNReal+t)
        (continuous_const.add continuous_id).continuousWithinAt
        (fun _ ht => add_le_add_right (mem_Ici.mp ht) _)
    have ht := hGe 0 (fun s => U ((T ω).toNNReal+s) ω) hR
    have hh : F (fun s => U ((T ω).toNNReal+s) ω) =
        if upper (fun s => U ((T ω).toNNReal+s)) a ω <
            lower (fun s => U ((T ω).toNNReal+s)) 0 ω then
            Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) a ω).toReal) else 0 := by
      let Z : ℝ≥0 → Unit → ℝ := fun t _ => 0+U ((T ω).toNNReal+t) ω
      let UU := fun t => U ((T ω).toNNReal+t)
      have hUp : upper Z a () = upper UU a ω := by simp only [upper,Z,UU,zero_add]
      have hLo : lower Z 0 () = lower UU 0 ω := by simp only [lower,Z,UU,zero_add]
      change F _ = (if upper Z a () < lower Z 0 () then
        Real.exp (-q*(upper Z a ()).toReal) else 0) at ht
      rw [hUp,hLo] at ht
      change F _ = (if upper UU a ω < lower UU 0 ω then
        Real.exp (-q*(upper UU a ω).toReal) else 0)
      by_cases he : upper UU a ω < lower UU 0 ω
      · rw [if_pos he] at ht ⊢
        exact ht
      · rw [if_neg he] at ht ⊢
        exact ht
    simp only [hh]
