-- Prove2me | solution 1 for SumsDifferences.pushEntropy_pair_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:08.388361+00:00
-- url     : https://prove2.me/submissions/f0320a2f-c94c-4633-834a-7526b9ed14f0

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Theorems.hex_85.hex_4d.Thm_SumsDifferences_pushEntropy_comp
public import Theorems.hex_4e.hex_ba.Thm_SumsDifferences_entropy_le_pushEntropy_fst_add_snd
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (f : ι → α) (g : ι → β) :
    pushEntropy s p (fun i => (f i, g i)) ≤ pushEntropy s p f + pushEntropy s p g := by
  classical
  set F : ι → α × β := fun i => (f i, g i) with hF
  set K := s.image F with hK
  set P := pushWeight s p F with hP
  have hP0 : ∀ z ∈ K, 0 ≤ P z := fun z _ => pushWeight_nonneg hp z
  have hPsum : ∑ z ∈ K, P z = 1 := by rw [hK, hP, sum_pushWeight, hsum]
  have h := entropy_le_pushEntropy_fst_add_snd hP0 hPsum
  have h1 : pushEntropy K P Prod.fst = pushEntropy s p f := by
    rw [hK, hP, ← pushEntropy_comp]
  have h2 : pushEntropy K P Prod.snd = pushEntropy s p g := by
    rw [hK, hP, ← pushEntropy_comp]
  rw [h1, h2] at h
  exact h
end SumsDifferences
