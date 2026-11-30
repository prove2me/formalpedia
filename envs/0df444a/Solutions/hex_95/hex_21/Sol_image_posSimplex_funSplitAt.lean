-- Prove2me | solution 1 for image_posSimplex_funSplitAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:44.980043+00:00
-- url     : https://prove2.me/submissions/f4ae332b-b10d-4c22-9245-dba86e44f3d4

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
theorem _root_.solution {α : Type*} [Fintype α] (i : α) (r : ℝ) :
    Homeomorph.funSplitAt ℝ i '' posSimplex α r = posSimplexSlices i r := by
  classical
  ext p
  constructor
  · rintro ⟨x, ⟨hx0, hxsum⟩, rfl⟩
    refine ⟨hx0 i, fun j => hx0 j, ?_⟩
    rw [Fintype.sum_eq_add_sum_subtype_ne x i] at hxsum
    exact hxsum
  · intro hp
    let e := Homeomorph.funSplitAt ℝ i
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    rcases hp with ⟨hpi, hp0, hpsum⟩
    have he := e.apply_symm_apply p
    have he1 : e.symm p i = p.1 := congrArg Prod.fst he
    have he2 : (fun j : {j : α // j ≠ i} => e.symm p j) = p.2 :=
      congrArg Prod.snd he
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        rw [he1]
        exact hpi
      · rw [congrFun he2 ⟨j, hji⟩]
        exact hp0 ⟨j, hji⟩
    · rw [Fintype.sum_eq_add_sum_subtype_ne]
      rw [he1, he2]
      exact hpsum
