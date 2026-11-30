-- Prove2me | solution 1 for Auto.phaseNorms_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:32:12.118031+00:00
-- url     : https://prove2.me/submissions/eb4ceba7-96c6-47ef-98d2-c23208bec0d1

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_38.hex_25.Thm_Auto_nrm4_phase_le

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : BddAbove (phaseNorms μ f) := by
  refine ⟨Real.sqrt N * nrmS μ f, ?_⟩
  rintro t ⟨c, hc, rfl⟩
  exact nrm4_phase_le hf c fun n ↦ le_of_eq (hc n)
end Auto
