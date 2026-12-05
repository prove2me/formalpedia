-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actual_negative_point_clocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:39:33.3674+00:00
-- url     : https://prove2.me/submissions/b0d345ea-a070-4214-8c88-c2f7dbd3d404

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_3a.hex_a7.Thm_Kyprianou_Ch08_StageB_negative_point_clock_after_strict_downcrossing
import Theorems.hex_89.hex_c2.Thm_Kyprianou_Ch08_StageB_strict_upper_germ_at_extended_stop
import Theorems.hex_ca.hex_2f.Thm_Kyprianou_Ch08_StageB_finite_positive_first_contact_in_closure
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch03 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- For an actual spectrally negative Lévy path, with the fixed-level
    no-early-contact law and upward regularity, the first negative point
    clock is the strict lower clock plus the restarted positive crossing
    clock. The downcrossed deficit is nonnegative, including via creeping. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X L : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hJ : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (hNoPos : ∀ w t, 0 < t → X t w ≤ L t w)
    (hUp : ∀ᵐ w ∂P, tauPlus X 0 w = 0)
    (x : ℝ) (hx : 0 < x) :
    let τ := tauMinus X (-x)
    let T := hitNegative X x
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Z : Ω → ℝ := fun w => -x-X (r w) w
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w - X (r w) w
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X t w = -x → τ w ≤ (t : WithTop ℝ≥0)) →
    Measurable T ∧ (∀ w, τ w ≠ ⊤ → 0 ≤ Z w) ∧
    (∀ᵐ w ∂P, τ w ≠ ⊤ →
      T w = (r w : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => Y w t) (Z w) ()) := by
  classical
  intro τ T r Z Y hBefore
  have hM (t : ℝ≥0) : Measurable (X t) := hJ.comp (measurable_const.prodMk measurable_id)
  obtain ⟨F,hF⟩ := completedNaturalFiltrationExistsV1 P X hM
  let B : Set ℝ := {-x}
  let U := firstEntranceTime X B
  let V := firstHittingTime X B
  have hTV : T = V := by
    funext w
    unfold T V B hitNegative firstHittingTime
    congr 1
    ext s
    simp only [mem_ofPred_eq, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, he, hv⟩; exact ⟨t, ⟨ht,hv⟩, he⟩
    · rintro ⟨t, ⟨ht,hv⟩, he⟩; exact ⟨t, ht, he, hv⟩
  have hFinite {a : WithTop ℝ≥0} (ha : a ≠ ⊤) : a = ((a.untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ha
    rw [← hs, WithTop.untopD_coe]
  have hT : MeasureTheory.IsStoppingTime F T := by
    rw [hTV]
    exact entranceHit_firstHittingIsStoppingTime_of_isClosed P F X hX hF B isClosed_singleton
      (fun w => (U w).untopD 0) (fun w => (V w).untopD 0)
      (fun _ h => hFinite (bne_iff_ne.mp h)) (fun _ h => hFinite (bne_iff_ne.mp h))
  have hDep := strict_upper_germ_at_extended_stop P F X hX hF hJ hR hUp T hT
  have hLower (w : Ω) (hfin : τ w ≠ ⊤) : X (r w) w ≤ -x := by
    have h := finite_positive_first_contact_in_closure (fun t => X t w) (Iio (-x))
      (r w) (hR w _) (hFinite hfin)
    simpa only [closure_Iio, mem_Iic] using h
  refine ⟨hT.measurable', fun w h => sub_nonneg.mpr (hLower w h), ?_⟩
  filter_upwards [hBefore,hDep] with w he hg
  intro hfin
  have hr0 : 0 < r w := by
    by_contra! h
    have hz : r w = 0 := le_antisymm h bot_le
    have hl := hLower w hfin
    rw [hz, hX.start_zero] at hl
    linarith
  let f (t : ℝ≥0) := X t w+x
  let ell (t : ℝ≥0) := L t w+x
  have h0 : f (r w) ≤ 0 := by dsimp [f]; linarith [hLower w hfin]
  have he' (t : ℝ≥0) (ht : 0 < t) (hf : f t = 0) : r w ≤ t := by
    have hz : X t w = -x := by dsimp [f] at hf; linarith
    exact WithTop.coe_le_coe.mp ((hFinite hfin).symm.trans_le (he t ht hz))
  have hTf : hitNegative (fun t (_ : Unit) => f t) 0 () = T w := by
    unfold hitNegative T
    congr 1
    ext s
    simp only [mem_ofPred_eq, neg_zero, f]
    constructor <;> rintro ⟨t, ht, heq, hv⟩ <;> exact ⟨t, ht, heq, by linarith⟩
  have hGerm (a : ℝ≥0) (ha : hitNegative (fun t (_ : Unit) => f t) 0 () = (a : WithTop ℝ≥0))
      (ε : ℝ≥0) (hε : 0 < ε) :
      ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ 0 < f (a+t) := by
    rw [hTf] at ha
    have hfinT : T w ≠ ⊤ := fun h => WithTop.coe_ne_top (ha.symm.trans h)
    have hxa := finite_positive_first_contact_in_closure (fun t => X t w) ({-x} : Set ℝ) a (hR w a) ha
    have hxEq : X a w = -x := by simpa using hxa
    obtain ⟨t, ht, hte, hv⟩ := hg hfinT ε hε
    rw [ha, WithTop.untopD_coe] at hv
    exact ⟨t,ht,hte, by dsimp [f]; linarith⟩
  have hC := negative_point_clock_after_strict_downcrossing f ell (r w) hr0 h0
    (fun t => (hR w t).add continuousWithinAt_const)
    (fun t ht => (hL w t ht).add tendsto_const_nhds)
    (fun t ht => by dsimp [f, ell]; linarith [hNoPos w t ht]) he' hGerm
  rw [hTf] at hC
  convert hC using 2
  unfold tauPlus
  congr 1
  ext s
  simp only [mem_ofPred_eq, f, Z, Y]
  constructor <;> rintro ⟨t,ht,hs,hv⟩ <;> exact ⟨t,ht,hs,by linarith⟩
