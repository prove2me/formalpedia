-- Prove2me | solution 1 for Nikodym.MultiQuad.linearIndependent_sqrt_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:26:22.670229+00:00
-- url     : https://prove2.me/submissions/72d4f2bf-40e0-4804-9d6e-d8cf73cb2b4a

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_2c.hex_87.Thm_Nikodym_MultiQuad_sum_eq_zero_imp
import Theorems.hex_2c.hex_74.Thm_Nikodym_MultiQuad_injective_of_pairwise_coprime
import Theorems.hex_92.hex_54.Thm_Nikodym_MultiQuad_admissible_image

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) :
    LinearIndependent ℚ (fun S : Finset (Fin m) => Real.sqrt (∏ j ∈ S, (r j : ℝ))) := by
  have hinj : Function.Injective r := injective_of_pairwise_coprime hr1 hcop
  have hadm : Admissible (univ.image r) := admissible_image hr1 hsq hcop
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  -- transport the coefficients to `Finset ℕ`
  let c : Finset ℕ → ℚ := fun T ↦ g (univ.filter fun j ↦ r j ∈ T)
  have hfilter : ∀ S : Finset (Fin m), (univ.filter fun j ↦ r j ∈ S.image r) = S := by
    intro S
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i, hi, hij⟩
      rwa [← hinj hij]
    · intro hj
      exact ⟨j, hj, rfl⟩
  have hpow : (univ.image r).powerset = univ.image fun S : Finset (Fin m) ↦ S.image r := by
    ext T
    simp only [mem_powerset, mem_image, mem_univ, true_and]
    constructor
    · intro hT
      refine ⟨univ.filter fun j ↦ r j ∈ T, ?_⟩
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hx
        obtain ⟨j, -, rfl⟩ := mem_image.1 (hT hx)
        exact ⟨j, hx, rfl⟩
    · rintro ⟨S, rfl⟩
      exact image_subset_image (subset_univ S)
  have himg_inj : ∀ S ∈ (univ : Finset (Finset (Fin m))),
      ∀ S' ∈ (univ : Finset (Finset (Fin m))), S.image r = S'.image r → S = S' :=
    fun S _ S' _ h ↦ (image_injective hinj) h
  have hsum : ∑ T ∈ (univ.image r).powerset, (c T : ℝ) * sqrtProd T = 0 := by
    rw [hpow, sum_image himg_inj, ← hg]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [c, hfilter, sqrtProd, Rat.smul_def]
    rw [prod_image fun x _ y _ h ↦ hinj h]
  have := sum_eq_zero_imp _ hadm c hsum (S.image r)
    (by rw [hpow]; exact mem_image_of_mem _ (mem_univ S))
  change g (univ.filter fun j ↦ r j ∈ S.image r) = 0 at this
  rwa [hfilter] at this
end Nikodym.MultiQuad
