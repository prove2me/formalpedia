-- Prove2me | solution 1 for SumsDifferences.condEntropy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:48.530546+00:00
-- url     : https://prove2.me/submissions/9b7ee795-0bcc-4b1f-9b59-4cc1b5d4e929

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_4d.hex_49.Thm_SumsDifferences_pushEntropy_comp_le


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (f : ι → α) (g : ι → β) : 0 ≤ condEntropy s p f g := by
  have := pushEntropy_comp_le hp (fun i => (f i, g i)) (fun z : α × β => z.2)
  simp only [condEntropy]
  linarith [this]
end SumsDifferences
