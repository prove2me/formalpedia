-- Prove2me | solution 1 for SumsDifferences.NonShannon.pushEntropy_copy_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:14.222614+00:00
-- url     : https://prove2.me/submissions/e22e16bc-b748-483d-ad32-aed7cbf5dab0

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Theorems.hex_ea.hex_b3.Thm_SumsDifferences_NonShannon_copy_sum_snd
public import Theorems.hex_0b.hex_2c.Thm_SumsDifferences_NonShannon_pushWeight_copy_snd
public import Theorems.hex_14.hex_3b.Thm_SumsDifferences_sum_negMulLog_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    [DecidableEq α] (F : ι → α) :
    pushEntropy (copySet s K) (copyW s p K) (fun q => F q.2) = pushEntropy s p F := by
  rw [← sum_negMulLog_pushWeight, ← sum_negMulLog_pushWeight]
  have : ∀ q ∈ copySet s K,
      -(copyW s p K q * Real.log (pushWeight (copySet s K) (copyW s p K) (fun q => F q.2) (F q.2)))
        = copyW s p K q * (-(Real.log (pushWeight s p F (F q.2)))) := by
    intro q _; rw [pushWeight_copy_snd hp K F]; ring
  rw [Finset.sum_congr rfl this, copy_sum_snd hp K (fun i => -(Real.log (pushWeight s p F (F i))))]
  exact Finset.sum_congr rfl fun i _ => by ring
end SumsDifferences.NonShannon
