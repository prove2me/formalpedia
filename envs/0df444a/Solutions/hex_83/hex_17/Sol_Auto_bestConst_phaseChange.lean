-- Prove2me | solution 1 for Auto.bestConst_phaseChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:01:10.251685+00:00
-- url     : https://prove2.me/submissions/ac793903-dc16-400c-8d37-3da44b1de569

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_f7.hex_26.Thm_Auto_phaseNorms_phaseChange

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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ = 1) : bestConst μ (phaseChange f c) = bestConst μ f := by
  unfold bestConst
  rw [phaseNorms_phaseChange μ f c hc]
end Auto
