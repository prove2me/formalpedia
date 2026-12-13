-- Prove2me | solution 1 for RefractedLevy2010.Bridges.unitPoissonIncrementLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:18:53.183652+00:00
-- url     : https://prove2.me/submissions/a4e1d336-0c31-4932-81ef-01dcdc8edf23

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℝ → ℝ)
    (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    P.map (fun ω => N ω t-N ω s) =
      (poissonMeasure (t-s).toNNReal).map (fun n : ℕ => (n:ℝ)) := by
  let X (ω : Ω) := N ω t-N ω s
  let L (ω : Ω) := Nat.floor (X ω)
  have hXm : Measurable X := (hN.meas t).sub (hN.meas s)
  have hLm : Measurable L := hXm.nat_floor
  have hE (ω : Ω) : (L ω:ℝ)=X ω := by
    obtain ⟨i,hi⟩ := hN.nat_valued ω s hs
    obtain ⟨j,hj⟩ := hN.nat_valued ω t (hs.trans hst)
    have H : i ≤ j := by
      have hh := hN.mono ω (mem_Ici.mpr hs) (mem_Ici.mpr (hs.trans hst)) hst
      rw [hi,hj] at hh
      exact_mod_cast hh
    have hX : X ω = ((j-i:ℕ):ℝ) := by dsimp only [X]; rw [hi,hj,Nat.cast_sub H]
    simp [L,hX]
  have hL : P.map L=poissonMeasure (t-s).toNNReal := by
    apply Measure.ext_of_singleton
    intro j
    rw [Measure.map_apply hLm (measurableSet_singleton _)]
    have H : L ⁻¹' {j}={ω | X ω=j} := by
      ext ω
      simp only [mem_preimage,mem_singleton_iff,mem_setOf_eq,← hE,Nat.cast_inj]
    rw [H]
    simpa only [X,one_mul] using hN.law s t hs hst j
  have H : (fun ω => N ω t-N ω s)=(fun n : ℕ => (n:ℝ)) ∘ L := by
    funext ω
    exact (hE ω).symm
  rw [H,← Measure.map_map (measurable_of_countable _) hLm,hL]
