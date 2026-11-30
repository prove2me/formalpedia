-- Prove2me | solution 1 for MeasureTheory.measurePreserving_piFinSnoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:53.251636+00:00
-- url     : https://prove2.me/submissions/09ce7257-6413-43fc-b456-f9c5a93bc4b7

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution {n : ℕ} {α : Fin (n + 1) → Type*}
    {m : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (MeasurableEquiv.piFinSnoc α)
      ((Measure.pi fun j : Fin n ↦ μ j.castSucc).prod (μ (Fin.last n))) (Measure.pi μ) := by
  refine ⟨(MeasurableEquiv.piFinSnoc α).measurable, (pi_eq fun s _ ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply, Fin.prod_univ_castSucc, ← pi_pi, ← prod_prod]
  congr 1 with p
  simp [Set.mem_prod, Fin.forall_iff_castSucc, MeasurableEquiv.piFinSnoc_apply,
    Fin.snoc_last, Fin.snoc_castSucc]
  exact and_comm
end MeasureTheory
