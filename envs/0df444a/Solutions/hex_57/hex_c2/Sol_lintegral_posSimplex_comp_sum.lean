-- Prove2me | solution 1 for lintegral_posSimplex_comp_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:02.587748+00:00
-- url     : https://prove2.me/submissions/cc2cc12c-3494-49b8-9fd7-69c3dd6ed8f8

module
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Theorems.hex_ab.hex_db.Thm_lintegral_posSimplexFin_comp_sum
public import Theorems.hex_86.hex_79.Thm_measurableSet_posSimplexFin


set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution {α : Type*} [Fintype α] [Nonempty α]
    (r : ℝ) (hr : 0 ≤ r) (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ x in posSimplex α r, g (∑ i, x i) =
      ∫⁻ s in Set.Icc (0 : ℝ) r,
        g s * (ENNReal.ofReal s ^ (Fintype.card α - 1) /
          Nat.factorial (Fintype.card α - 1)) := by
  let σ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let e : (Fin (Fintype.card α) → ℝ) ≃ᵐ (α → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : α => ℝ) σ
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : α => ℝ) σ
  have hn : 0 < Fintype.card α := Fintype.card_pos
  have hsum (y : Fin (Fintype.card α) → ℝ) :
      ∑ j, e y j = ∑ i, y i := by
    calc
      ∑ j, e y j = ∑ i, e y (σ i) := (σ.sum_comp _).symm
      _ = ∑ i, y i := by
          apply Finset.sum_congr rfl
          intro i _
          exact Equiv.piCongrLeft_apply_apply (P := fun _ : α => ℝ) σ y i
  have himage : e ⁻¹' posSimplex α r = posSimplexFin (Fintype.card α) r := by
    ext y
    constructor
    · intro hy
      have hy' : e y ∈ posSimplex α r := hy
      rcases hy' with ⟨hy0, hys⟩
      refine ⟨?_, ?_⟩
      · intro i
        have := hy0 (σ i)
        simpa [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using this
      · simpa [hsum] using hys
    · intro hy
      rcases hy with ⟨hy0, hys⟩
      refine ⟨?_, ?_⟩
      · intro j
        simpa [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using hy0 (σ.symm j)
      · simpa [hsum] using hys
  calc
    ∫⁻ x in posSimplex α r, g (∑ i, x i) =
        ∫⁻ y in e ⁻¹' posSimplex α r, g (∑ j, e y j) :=
      (hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding _ _).symm
    _ = ∫⁻ y in posSimplexFin (Fintype.card α) r, g (∑ i, y i) := by
      rw [himage]
      apply setLIntegral_congr_fun (measurableSet_posSimplexFin _ _)
      intro y _
      exact congrArg g (hsum y)
    _ = _ := lintegral_posSimplexFin_comp_sum (Fintype.card α) hn r hr g hg
