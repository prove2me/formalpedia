-- Prove2me | solution 1 for SumsDifferences.pushEntropy_submodular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:58.134947+00:00
-- url     : https://prove2.me/submissions/4baab013-aab7-4756-9f97-cb15f8f34cfd

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_91.hex_6e.Thm_SumsDifferences_entropy_add_pushEntropy_mid_le
public import Theorems.hex_85.hex_4d.Thm_SumsDifferences_pushEntropy_comp
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (f : ι → α) (g : ι → β) (h : ι → γ) :
    pushEntropy s p (fun i => (f i, g i, h i)) + pushEntropy s p g
      ≤ pushEntropy s p (fun i => (f i, g i)) + pushEntropy s p (fun i => (g i, h i)) := by
  classical
  set F : ι → α × β × γ := fun i => (f i, g i, h i) with hF
  set K := s.image F with hK
  set P := pushWeight s p F with hP
  have hP0 : ∀ z ∈ K, 0 ≤ P z := fun z _ => pushWeight_nonneg hp z
  have hPsum : ∑ z ∈ K, P z = 1 := by rw [hK, hP, sum_pushWeight, hsum]
  have key := entropy_add_pushEntropy_mid_le hP0 hPsum
  have h0 : pushEntropy s p F = entropy K P := rfl
  have h2 : pushEntropy K P (fun z : α × β × γ => z.2.1) = pushEntropy s p g := by
    rw [hK, hP, ← pushEntropy_comp]
  have h12 : pushEntropy K P (fun z : α × β × γ => (z.1, z.2.1))
      = pushEntropy s p (fun i => (f i, g i)) := by
    rw [hK, hP, ← pushEntropy_comp]
  have h23 : pushEntropy K P (fun z : α × β × γ => (z.2.1, z.2.2))
      = pushEntropy s p (fun i => (g i, h i)) := by
    rw [hK, hP, ← pushEntropy_comp]
  rw [h2, h12, h23, ← h0] at key
  exact key
end SumsDifferences
