-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.pushEntropy_eq_entropy_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:38:43.765036+00:00
-- url     : https://prove2.me/submissions/42d9041e-28ab-4506-b86e-6a8c9db9b7fd

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {ι ι' α : Type*}
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution [DecidableEq α] {Ω : Finset ι} {p : ι → ℝ}
    {F : ι → α} (hF : Set.InjOn F Ω) : pushEntropy Ω p F = entropy Ω p := by
  classical
  have hw : ∀ i ∈ Ω, pushWeight Ω p F (F i) = p i := by
    intro i hi
    simp only [pushWeight]
    rw [Finset.sum_eq_single i
      (fun j hj hji => absurd (hF (Finset.mem_filter.mp hj).1 hi (Finset.mem_filter.mp hj).2) hji)
      (fun hi' => (hi' (Finset.mem_filter.mpr ⟨hi, rfl⟩)).elim)]
  simp only [pushEntropy, entropy]
  rw [Finset.sum_image (fun x hx y hy hxy => hF hx hy hxy)]
  exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]
end SumsDifferences.CoupledEntropy
