-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceStrictUpperContactBVWithDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:24:33.533303+00:00
-- url     : https://prove2.me/submissions/c71b48cd-5a85-424c-98c4-23eb6bbebadd

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_4a.hex_43.Thm_Kyprianou_Ch09_B1_sourceFirstUpperContactWithoutDriftV1
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
set_option autoImplicit false

/-- The actual strict writer clock is a stopping time, and a finite crossing
from below contacts the barrier. Escape to positive infinity makes it finite. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hDrift : ∀ᵐ w ∂P, Tendsto (fun t : ℝ≥0 => X t w) atTop atTop)
    (x a : ℝ) :
    let σ := firstStrictAbove (fun t w => x + X t w) a
    AdmissibleStop F σ ∧
      (∀ᵐ w ∂P, σ w ≠ ⊤) ∧
      (∀ᵐ w ∂P, (x ≤ a →
        (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ w → x + X t w ≤ a) ∧
        (∀ t : ℝ≥0, σ w = (t : WithTop ℝ≥0) → x + X t w = a)) ∧
        (a < x → σ w = 0)) := by
  intro σ
  letI : F.IsRightContinuous := ⟨by
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hX.2.2 t]
    exact le_rfl⟩
  have hPast (s t : ℝ≥0) (hst : s ≤ t) : Measurable[F t] (X s) := by
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)
  have hNull (t : ℝ≥0) (C : Set Ω) (hC : P C = 0) : MeasurableSet[F t] C := by
    rw [hX.2.1 t]
    let N := toMeasurable P C
    have hNm : @MeasurableSet Ω m N := measurableSet_toMeasurable P C
    have hN0 : P N = 0 := (measure_toMeasurable (μ := P) C).trans hC
    have hNC : C ⊆ N := subset_toMeasurable P C
    let mN := MeasurableSpace.generateFrom {B : Set Ω |
      ∃ N : Set Ω, @MeasurableSet Ω m N ∧ P N = 0 ∧ B ⊆ N}
    have hCn : @MeasurableSet Ω mN C := MeasurableSpace.measurableSet_generateFrom
      ⟨N, hNm, hN0, hNC⟩
    exact (show mN ≤ PerfCorrMSQ.natFiltr X t ⊔ mN from le_sup_right) C hCn
  have hSame : σ = tauPlus X (a-x) := by
    funext w
    change firstStrictAbove (fun t w => x + X t w) a w = _
    unfold firstStrictAbove tauPlus
    congr 1
    ext v
    constructor
    · rintro ⟨t,ht,hx,rfl⟩
      exact ⟨t, ht, rfl, by linarith⟩
    · rintro ⟨t,ht,rfl,hx⟩
      exact ⟨t, ht, by linarith, rfl⟩
  refine ⟨?_,?_,?_⟩
  · rw [hSame]
    exact strictPassageStoppingTimeWithPastNullSetsV1 P F X (a-x) hPast hNull
      (hX.1.cadlag_ae.mono (fun _ h t => (h t).1))
  · filter_upwards [hDrift] with w hw
    have hev : ∀ᶠ t : ℝ≥0 in atTop, a-x < X t w := hw.eventually (eventually_gt_atTop _)
    obtain ⟨t,ht,hx⟩ := ((eventually_gt_atTop (0 : ℝ≥0)).and hev).exists
    have h := sInf_le (s := {v : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ a < x + X t w ∧ v = (t : WithTop ℝ≥0)})
      (show (t : WithTop ℝ≥0) ∈ _ from ⟨t,ht,by linarith,rfl⟩)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top h
  · filter_upwards [hX.1.cadlag_ae, hBV.2.2.2.1, hBV.2.2.2.2.1] with w hCad hRep hS
    let f := fun t : ℝ≥0 => x + X t w
    have h0 : f 0 = x := by simp [f,hX.1.start_zero]
    have hR (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t :=
      continuousWithinAt_const.add (hCad t).1
    have hGrowth (s t : ℝ≥0) (hst : s ≤ t) : f t ≤ f s + d*((t : ℝ)-s) := by
      have hst' := hS.2 s t hst
      dsimp [f]
      rw [hRep t,hRep s]
      linarith
    constructor
    · intro hxa
      obtain ⟨hBefore,hAt⟩ := sourceFirstUpperContactWithoutDriftV1 f a d (h0 ▸ hxa)
        hR hGrowth (fun y => a < y) (fun _ h => h.le) (fun _ h => h)
      exact ⟨fun t ht => (lt_or_eq_of_le ht).elim (hBefore t) (fun he => (hAt t he.symm).le), hAt⟩
    · intro hax
      by_contra hn
      have hpos : (0 : WithTop ℝ≥0) < σ w := lt_of_le_of_ne bot_le (Ne.symm hn)
      have hev : ∀ᶠ t in 𝓝[Ici (0 : ℝ≥0)] 0, f t > a :=
        hR 0 (Ioi_mem_nhds (h0.symm ▸ hax))
      obtain ⟨v,hv,hI⟩ := (nhdsGE_basis_Ico (0 : ℝ≥0)).eventually_iff.mp hev
      cases hσ : σ w using WithTop.recTopCoe with
      | top =>
        obtain ⟨t,ht,htv⟩ := exists_between hv
        have hn' : σ w ≤ (t : WithTop ℝ≥0) :=
          sInf_le ⟨t,ht,hI ⟨ht.le,htv⟩,rfl⟩
        exact (not_le_of_gt (WithTop.coe_lt_top t)) (hσ ▸ hn')
      | coe u =>
        have hu : 0 < u := WithTop.coe_lt_coe.mp (hσ ▸ hpos)
        obtain ⟨t,ht,htv⟩ := exists_between (lt_min hv hu)
        have hn' : σ w ≤ (t : WithTop ℝ≥0) :=
          sInf_le ⟨t,ht,hI ⟨ht.le,htv.trans_le (min_le_left _ _)⟩,rfl⟩
        exact ((lt_of_lt_of_le htv (min_le_right _ _)).not_ge)
          (WithTop.coe_le_coe.mp (hσ ▸ hn'))
