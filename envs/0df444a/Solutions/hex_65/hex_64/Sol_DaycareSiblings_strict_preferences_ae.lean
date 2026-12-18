-- Prove2me | solution 1 for DaycareSiblings.strict_preferences_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:11:43.942174+00:00
-- url     : https://prove2.me/submissions/bcc7391b-990c-4c3c-9e4f-e4fec97fad47

import Mathlib

open MeasureTheory ProbabilityTheory

theorem solution {Ω T S : Type*} [MeasurableSpace Ω] [Finite T] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [NullSingletonClass μ]
    (ε : T → Ω → ℝ) (hεmeas : ∀ t, Measurable (ε t)) (hεind : iIndepFun ε P)
    (hεlaw : ∀ t, P.map (ε t) = μ)
    (ν : Ω → S) (hνmeas : Measurable ν) (hνind : IndepFun ν (fun ω t => ε t ω) P)
    (V : S → T → ℝ) (hV : ∀ t, Measurable (fun s => V s t)) :
    ∀ᵐ ω ∂P, Function.Injective (fun t => V (ν ω) t + ε t ω) := by
  -- pairwise ties are null
  have htie : ∀ s t : T, s ≠ t → ∀ᵐ ω ∂P, V (ν ω) s + ε s ω ≠ V (ν ω) t + ε t ω := by
    intro s t hst
    rw [ae_iff]
    simp only [ne_eq, not_not]
    set X := ε s
    set Y := ε t
    have hXY : IndepFun X Y P := hεind.indepFun hst
    have hlawXY : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hεmeas s).aemeasurable
        (hεmeas t).aemeasurable).1 hXY
    have hφ : Measurable (fun e : T → ℝ => (e s, e t)) :=
      (measurable_pi_apply s).prodMk (measurable_pi_apply t)
    have hE : Measurable (fun ω t => ε t ω) := measurable_pi_lambda _ hεmeas
    have hind2 : IndepFun (fun ω => (X ω, Y ω)) ν P :=
      hνind.symm.comp hφ measurable_id
    have hXYm : Measurable (fun ω => (X ω, Y ω)) := (hεmeas s).prodMk (hεmeas t)
    have hlaw : P.map (fun ω => ((X ω, Y ω), ν ω)) = ((P.map X).prod (P.map Y)).prod (P.map ν) := by
      rw [← hlawXY]
      exact (indepFun_iff_map_prod_eq_prod_map_map hXYm.aemeasurable hνmeas.aemeasurable).1 hind2
    set Sset : Set ((ℝ × ℝ) × S) := {p | V p.2 s + p.1.1 = V p.2 t + p.1.2} with hSset
    have hSm : MeasurableSet Sset :=
      measurableSet_eq_fun (((hV s).comp measurable_snd).add (measurable_fst.comp measurable_fst))
        (((hV t).comp measurable_snd).add (measurable_snd.comp measurable_fst))
    have hpre : {ω | V (ν ω) s + ε s ω = V (ν ω) t + ε t ω} =
        (fun ω => ((X ω, Y ω), ν ω)) ⁻¹' Sset := rfl
    rw [hpre, ← Measure.map_apply (hXYm.prodMk hνmeas) hSm, hlaw,
      Measure.prod_apply_symm hSm]
    have hin : ∀ z : S, ((P.map X).prod (P.map Y)) ((fun x => (x, z)) ⁻¹' Sset) = 0 := by
      intro z
      have hm : MeasurableSet ((fun x => (x, z)) ⁻¹' Sset) :=
        measurable_prodMk_right hSm
      rw [Measure.prod_apply_symm hm]
      have h0 : ∀ y : ℝ, (P.map X) ((fun x => (x, y)) ⁻¹' ((fun x => (x, z)) ⁻¹' Sset)) = 0 := by
        intro y
        have : (fun x => (x, y)) ⁻¹' ((fun x => (x, z)) ⁻¹' Sset) = {V z t + y - V z s} := by
          ext x
          simp only [Set.mem_preimage, hSset, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor <;> intro h <;> linarith
        rw [this, hεlaw s]
        exact measure_singleton _
      simp [h0]
    simp [hin]
  have hall : ∀ᵐ ω ∂P, ∀ p : {q : T × T // q.1 ≠ q.2},
      V (ν ω) p.1.1 + ε p.1.1 ω ≠ V (ν ω) p.1.2 + ε p.1.2 ω := by
    have : Finite {q : T × T // q.1 ≠ q.2} := inferInstance
    rw [ae_all_iff]
    exact fun p => htie _ _ p.2
  filter_upwards [hall] with ω hω
  intro a b hab
  by_contra hne
  exact hω ⟨(a, b), hne⟩ hab
