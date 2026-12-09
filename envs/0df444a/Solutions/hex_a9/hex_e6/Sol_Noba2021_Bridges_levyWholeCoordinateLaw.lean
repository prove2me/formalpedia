-- Prove2me | solution 1 for Noba2021.Bridges.levyWholeCoordinateLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:49:31.273474+00:00
-- url     : https://prove2.me/submissions/bfd7fa19-def4-4119-bb7d-895bcd698706

import Theorems.hex_22.hex_0e.Thm_Noba2021_Bridges_levyGridPositionLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t)) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  classical
  let A (ω : Ω) (t : ℝ≥0) := X t ω
  let B (ω : Ω') (t : ℝ≥0) := Y t ω
  have hA : Measurable A := measurable_pi_lambda _ hXm
  have hB : Measurable B := measurable_pi_lambda _ hYm
  letI : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  letI : IsProbabilityMeasure (Q.map B) := Measure.isProbabilityMeasure_map hB.aemeasurable
  change P.map A = Q.map B
  have H (I : Finset ℝ≥0) :
      (P.map A).map (I.restrict (π := fun _ => ℝ)) = (Q.map B).map (I.restrict (π := fun _ => ℝ)) := by
    let J := insert (0:ℝ≥0) I
    have hJ : (0:ℝ≥0) ∈ J := Finset.mem_insert_self _ _
    let n := J.card - 1
    have hn : J.card=n+1 := by
      have hh := Finset.card_pos.mpr (show J.Nonempty from ⟨_,hJ⟩)
      dsimp [n]; omega
    let e := Finset.orderIsoOfFin J hn
    let u (i : Fin (n+1)) : ℝ≥0 := (e i).val
    have hu : Monotone u := fun _ _ h => e.monotone h
    obtain ⟨i,hi⟩ := e.surjective (⟨0,hJ⟩:J)
    have h0 : u 0=0 := by
      have hh := hu (Fin.zero_le i)
      have hi' : u i=0 := congrArg Subtype.val hi
      rw [hi'] at hh
      exact le_antisymm hh zero_le
    let k (t : I) := e.symm ⟨t.val,Finset.mem_insert_of_mem t.property⟩
    let G (p : Fin (n+1) → ℝ) (t : I) := p (k t)
    have hG : Measurable G := measurable_pi_lambda _ (fun i => measurable_pi_apply (k i))
    have hax : I.restrict (π := fun _ => ℝ) ∘ A = G ∘ (fun ω i => X (u i) ω) := by
      funext ω t
      change X t.val ω = X (u (k t)) ω
      rw [show u (k t)=t.val from congrArg Subtype.val (e.apply_symm_apply _)]
    have hby : I.restrict (π := fun _ => ℝ) ∘ B = G ∘ (fun ω i => Y (u i) ω) := by
      funext ω t
      change Y t.val ω = Y (u (k t)) ω
      rw [show u (k t)=t.val from congrArg Subtype.val (e.apply_symm_apply _)]
    rw [Measure.map_map (Finset.measurable_restrict I) hA,
      Measure.map_map (Finset.measurable_restrict I) hB,hax,hby,
      ← Measure.map_map hG (measurable_pi_lambda _ (fun i => hXm _)),
      ← Measure.map_map hG (measurable_pi_lambda _ (fun i => hYm _)),
      Noba2021.Bridges.levyGridPositionLaw P Q X Y hX hY hXm hYm hLaw n u hu h0]
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℝ≥0 => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) (by simp)
  obtain ⟨I,S,hS,rfl⟩ := (mem_measurableCylinders _).mp hs
  have h := congrArg (fun m : Measure (I → ℝ) => m S) (H I)
  have hm : Measurable (I.restrict (π := fun _ => ℝ)) := Finset.measurable_restrict I
  have h₁ := Measure.map_apply (μ := P.map A) hm hS
  have h₂ := Measure.map_apply (μ := Q.map B) hm hS
  change (P.map A) (I.restrict ⁻¹' S) = (Q.map B) (I.restrict ⁻¹' S)
  exact h₁.symm.trans (h.trans h₂)
