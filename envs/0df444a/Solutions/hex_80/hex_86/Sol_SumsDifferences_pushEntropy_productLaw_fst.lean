-- Prove2me | solution 1 for SumsDifferences.pushEntropy_productLaw_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:41.442476+00:00
-- url     : https://prove2.me/submissions/3828819b-e47c-4cb1-b53d-3e5fd18209f7

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Theorems.hex_0e.hex_cf.Thm_SumsDifferences_productLaw_nonneg
public import Theorems.hex_3f.hex_2f.Thm_SumsDifferences_pushEntropy_productLaw_pair
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] {Ω : Finset ι} {Λ : Finset ν}
    {p : ι → ℝ} {r : ν → ℝ} (hp : ∀ i ∈ Ω, 0 ≤ p i) (hr : ∀ j ∈ Λ, 0 ≤ r j)
    (hpsum : ∑ i ∈ Ω, p i = 1) (hrsum : ∑ j ∈ Λ, r j = 1) (f : ι → α) :
    pushEntropy (Ω ×ˢ Λ) (productLaw p r) (fun z => f z.1) = pushEntropy Ω p f := by
  classical
  have h := pushEntropy_productLaw_pair (β := Unit) hp hr hpsum hrsum f (fun _ => ())
  have h0 : pushEntropy Λ r (fun _ : ν => ()) = 0 := by
    simp only [pushEntropy, entropy]
    rcases Finset.eq_empty_or_nonempty Λ with h' | h'
    · simp [h']
    · have : Λ.image (fun _ : ν => ()) = {()} := by
        ext u; simp [Finset.mem_image, h'.exists_mem]
      rw [this]
      simp only [Finset.sum_singleton]
      have : pushWeight Λ r (fun _ : ν => ()) () = 1 := by
        simpa [pushWeight] using hrsum
      rw [this]
      simp [Real.negMulLog]
  rw [h0, add_zero] at h
  rw [← h]
  refine pushEntropy_eq_of_comp (productLaw_nonneg hp hr) (ψ := fun a : α => (a, ()))
    (χ := fun z : α × Unit => z.1) (fun _ _ => rfl) (fun _ _ => rfl)
end SumsDifferences
