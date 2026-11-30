-- Prove2me | solution 1 for image_posSimplexFin_piFinSuccAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:41.893657+00:00
-- url     : https://prove2.me/submissions/34161870-bf3f-427f-91f6-5fa65dba00dc

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution (n : ℕ) (r : ℝ) :
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    e '' posSimplexFin (n + 1) r = posSimplexFinSuccSlices n r := by
  dsimp only
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨hx0, hxsum⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [e, posSimplexFinSuccSlices] using hx0 0
    · intro i
      change 0 ≤ x (Fin.succ i)
      exact hx0 (Fin.succ i)
    · change x 0 + ∑ i, x (Fin.succ i) ≤ r
      simpa [Fin.sum_univ_succ] using hxsum
  · intro hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    rcases hp with ⟨ht0, hp0, hsum⟩
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [e] using ht0
      · change 0 ≤ p.2 j
        exact hp0 j
    · have hp := e.apply_symm_apply p
      have hp1 : (e.symm p) 0 = p.1 := congrArg Prod.fst hp
      have hp2 : (fun i => (e.symm p) (Fin.succ i)) = p.2 := congrArg Prod.snd hp
      rw [Fin.sum_univ_succ, hp1, hp2]
      exact hsum
