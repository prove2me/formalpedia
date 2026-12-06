-- Prove2me | solution 1 for Kyprianou.Ch09.Games.gameSaddleVerificationOriginalFalse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:31:19.504946+00:00
-- url     : https://prove2.me/submissions/02d46597-a4e1-4e06-9f41-05ffae3e9992

import Mathlib
import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

open Kyprianou.Ch09

private theorem zeroSource :
    letI : MeasurableSpace Unit := ⊥
    B1.SourceModel (Measure.dirac ()) (fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ))
      (⊥ : Filtration ℝ≥0 (⊥ : MeasurableSpace Unit)) := by
  letI : MeasurableSpace Unit := ⊥
  let P : Measure Unit := Measure.dirac ()
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n t ht
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S sets hs
    change P (⋂ i ∈ S, (fun _ : Unit => (0 : ℝ) - 0) ⁻¹' sets i) =
      ∏ i ∈ S, P ((fun _ : Unit => (0 : ℝ) - 0) ⁻¹' sets i)
    simp only [sub_self]
    by_cases hall : ∀ i ∈ S, (0 : ℝ) ∈ sets i
    · have hpre : ∀ i ∈ S, (fun _ : Unit => (0 : ℝ)) ⁻¹' sets i = univ := by
        intro i hi
        ext w
        simp [hall i hi]
      have hI : (⋂ i ∈ S, (fun _ : Unit => (0 : ℝ)) ⁻¹' sets i) = univ := by
        ext w
        simpa using hall
      rw [hI]
      simp only [measure_univ]
      exact (Finset.prod_eq_one fun i hi => by rw [hpre i hi, measure_univ]).symm
    · push_neg at hall
      obtain ⟨i, hi, hni⟩ := hall
      have hpre : (fun _ : Unit => (0 : ℝ)) ⁻¹' sets i = ∅ := by
        ext w
        simp [hni]
      have hI : (⋂ i ∈ S, (fun _ : Unit => (0 : ℝ)) ⁻¹' sets i) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun w hw =>
          hni ((mem_iInter.mp (mem_iInter.mp hw i)) hi)
      rw [hI, measure_empty]
      exact (Finset.prod_eq_zero hi (by rw [hpre, measure_empty])).symm
  · intro s h
    change IdentDistrib (fun _ : Unit => (0 : ℝ) - 0)
      (fun _ : Unit => (0 : ℝ) - 0) P P
    exact IdentDistrib.refl measurable_const.aemeasurable
  · refine ae_of_all _ fun w t => ?_
    exact ⟨continuousWithinAt_const, 0, tendsto_const_nhds⟩
  · intro t
    change (⊥ : MeasurableSpace Unit) =
      PerfCorrMSQ.natFiltr (fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) t ⊔ _
    apply le_antisymm bot_le
    apply sup_le
    · simp [PerfCorrMSQ.natFiltr]
    · apply MeasurableSpace.generateFrom_le
      intro A hA
      by_cases h : () ∈ A
      · have hAu : A = univ := by ext w; cases w; simp [h]
        simpa [hAu] using (@MeasurableSet.univ Unit (⊥ : MeasurableSpace Unit))
      · have hAe : A = ∅ := by ext w; cases w; simp [h]
        simpa [hAe] using (@MeasurableSet.empty Unit (⊥ : MeasurableSpace Unit))
  · intro t
    change (⊥ : MeasurableSpace Unit) = ⨅ s ∈ Ioi t, ⊥
    apply le_antisymm bot_le
    exact iInf₂_le (f := fun (s : ℝ≥0) (_ : s ∈ Ioi t) => (⊥ : MeasurableSpace Unit))
      (t + 1) (by simp)

private theorem zero_lower_game_value {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) :
    B1.genericGameValue P F X (fun _ => 0) (fun _ => 2) 0 0
      (fun _ => 0) (fun _ => 0) = 0 := by
  let T := fun (_ : Ω) => (⊤ : WithTop ℝ≥0)
  have hT : B1.AdmissibleStop F T := by
    intro t
    change MeasurableSet[F t] {w : Ω | (⊤ : WithTop ℝ≥0) ≤ ↑t}
    simp
  have h0 : ∀ τ σ : Ω → WithTop ℝ≥0, 0 ≤ ∫ w,
      B1.gameGain X (fun _ => 0) (fun _ => 2) 0 0
        (fun _ => 0) (fun _ => 0) τ σ w ∂P := by
    intro τ σ
    apply integral_nonneg
    intro w
    unfold B1.gameGain
    split
    · rcases eq_or_ne (τ w) ⊤ with he|hne
      · simp [B1.stoppedGain, he]
      · lift τ w to ℝ≥0 using hne with s hs
        simp [B1.stoppedGain, ← hs]
    · rcases eq_or_ne (σ w) ⊤ with he|hne
      · simp [B1.stoppedGain, he]
      · lift σ w to ℝ≥0 using hne with s hs
        simp [B1.stoppedGain, ← hs]
  have hf : ∀ τ : Ω → WithTop ℝ≥0,
      (∫ w, B1.gameGain X (fun _ => 0) (fun _ => 2) 0 0
        (fun _ => 0) (fun _ => 0) τ T w ∂P) = 0 := by
    intro τ
    have he : (fun w => B1.gameGain X (fun _ => 0) (fun _ => 2) 0 0
        (fun _ => 0) (fun _ => 0) τ T w) = fun _ => 0 := by
      funext w
      have hτ : τ w ≤ T w := le_top
      rw [B1.gameGain, if_pos hτ]
      rcases eq_or_ne (τ w) ⊤ with h|h
      · simp [B1.stoppedGain, h]
      · lift τ w to ℝ≥0 using h with s hs
        simp [B1.stoppedGain, ← hs]
    rw [he, integral_zero]
  have hs : ∀ τ : Ω → WithTop ℝ≥0, sInf {b : ℝ | ∃ σ : Ω → WithTop ℝ≥0,
      B1.AdmissibleStop F σ ∧
      b = ∫ w, B1.gameGain X (fun _ => 0) (fun _ => 2) 0 0
        (fun _ => 0) (fun _ => 0) τ σ w ∂P} = 0 := by
    intro τ
    have hm : 0 ∈ {b : ℝ | ∃ σ : Ω → WithTop ℝ≥0,
        B1.AdmissibleStop F σ ∧
        b = ∫ w, B1.gameGain X (fun _ => 0) (fun _ => 2) 0 0
          (fun _ => 0) (fun _ => 0) τ σ w ∂P} := ⟨T, hT, (hf τ).symm⟩
    exact le_antisymm (csInf_le ⟨0, by rintro b ⟨σ, _, rfl⟩; exact h0 τ σ⟩ hm)
      (le_csInf ⟨0, hm⟩ (by rintro b ⟨σ, _, rfl⟩; exact h0 τ σ))
  unfold B1.genericGameValue
  simp only [hs]
  have he : {a : ℝ | ∃ τ : Ω → WithTop ℝ≥0, B1.AdmissibleStop F τ ∧ a = 0} = {0} := by
    ext a
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨T, hT, h⟩⟩
  rw [he, csSup_singleton]

theorem solution :
    ¬ Kyprianou.Ch09.gameSaddleVerification := by
  intro h
  letI : MeasurableSpace Unit := ⊥
  let P : Measure Unit := Measure.dirac ()
  let F : Filtration ℝ≥0 (⊥ : MeasurableSpace Unit) := ⊥
  let X : ℝ≥0 → Unit → ℝ := fun _ _ => 0
  let τ : ℝ → Unit → WithTop ℝ≥0 := fun _ _ => ⊤
  let σ : ℝ → Unit → WithTop ℝ≥0 := fun _ _ => ↑(0 : ℝ≥0)
  have hτ : ∀ x, B1.AdmissibleStop F (τ x) := by
    intro x t
    simp [τ]
  have hσ : ∀ x, B1.AdmissibleStop F (σ x) := by
    intro x t
    simp [σ]
  have hstop (x : ℝ) (s : Unit → WithTop ℝ≥0) :
      B1.stoppedDiscountedValue X (fun _ => 2) 0 x s = fun _ _ => 2 := by
    funext t w
    unfold B1.stoppedDiscountedValue
    split
    · cases h : s w using WithTop.recTopCoe <;> simp [h]
    · simp
  have hu : ∀ x : ℝ, Integrable (fun _ : Unit =>
      sSup {z : ℝ | ∃ t : ℝ≥0, z = Real.exp (-(0 : ℝ) * (t : ℝ)) * 2}) P := by
    intro x
    have he : {z : ℝ | ∃ t : ℝ≥0, z = Real.exp (-(0 : ℝ) * (t : ℝ)) * 2} = {2} := by
      ext z
      simp
    simpa only [he, csSup_singleton] using (integrable_const (μ := P) (2 : ℝ))
  have hm := h P F X 0 (fun _ => 0) (fun _ => 2) (fun _ => 2) τ σ
    (fun _ _ => 0) (fun _ _ => 0) zeroSource le_rfl
    ⟨continuous_const, continuous_const, fun _ => ⟨le_rfl, by norm_num⟩⟩
    (fun x => ae_of_all _ fun w => by simp [tendsto_const_nhds])
    hu hτ hσ (by intro x; norm_num) (fun _ => le_rfl)
    (fun x => ae_of_all _ fun w hne => False.elim (hne rfl))
    (fun x => ae_of_all _ fun _ _ _ _ => rfl)
    (fun x => by rw [hstop]; exact (martingale_const F P (2 : ℝ)).submartingale)
    (fun x => by rw [hstop]; exact (martingale_const F P (2 : ℝ)).supermartingale)
    (fun x => by rw [hstop]; exact ae_of_all _ fun _ _ => continuousWithinAt_const)
    (fun x => by rw [hstop]; exact ae_of_all _ fun _ _ => continuousWithinAt_const) 0
  rw [zero_lower_game_value] at hm
  norm_num at hm
