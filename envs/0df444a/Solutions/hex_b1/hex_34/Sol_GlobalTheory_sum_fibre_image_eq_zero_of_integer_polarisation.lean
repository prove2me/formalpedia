-- Prove2me | solution 1 for GlobalTheory.sum_fibre_image_eq_zero_of_integer_polarisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:33:36.422583+00:00
-- url     : https://prove2.me/submissions/11954ad3-ecfd-4e61-9790-5e0f1f90a2d7

import Mathlib
import Definitions.hex_45.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermSumZeroOfPolynomialIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BigOperators
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (D : ℕ) (E : (Fin D → Fin D) → ℝ)
    (h : ∀ n : Fin D → ℤ, ∑ a : Fin D → Fin D, (∏ j, (n (a j) : ℝ)) * E a = 0) :
    ∀ S : Finset (Fin D), ∑ a ∈ (univ : Finset (Fin D → Fin D)).filter (fun a => univ.image a = S), E a = 0 := by

  have hf : ∀ S : Finset (Fin D),
      ∑ a ∈ (univ : Finset (Fin D → Fin D)).filter (fun a => univ.image a ⊆ S), E a = 0 := by
    intro S
    have := h (fun i => if i ∈ S then 1 else 0)
    rw [← this, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hs : univ.image a ⊆ S
    · have : ∀ j, a j ∈ S := fun j => hs (Finset.mem_image_of_mem a (Finset.mem_univ j))
      simp [this, hs]
    · rw [if_neg hs]
      have : ∃ j, a j ∉ S := by
        by_contra hc
        push_neg at hc
        apply hs
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact hc j
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    have hsplit : ∑ a ∈ (univ : Finset (Fin D → Fin D)).filter (fun a => univ.image a ⊆ S), E a
        = ∑ T ∈ S.powerset, ∑ a ∈ ((univ : Finset (Fin D → Fin D)).filter (fun a => univ.image a ⊆ S)).filter
            (fun a => univ.image a = T), E a := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro a ha
      simpa using (Finset.mem_filter.mp ha).2
    rw [hf S, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S)] at hsplit
    have hrest : ∑ T ∈ S.powerset.erase S, ∑ a ∈ ((univ : Finset (Fin D → Fin D)).filter (fun a => univ.image a ⊆ S)).filter
            (fun a => univ.image a = T), E a = 0 := by
      refine Finset.sum_eq_zero (fun T hT => ?_)
      obtain ⟨hTS, hTsub⟩ := Finset.mem_erase.mp hT
      have hss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hTsub, hTS⟩
      rw [← ih T hss, Finset.filter_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hss.subset, h⟩
    rw [hrest, add_zero, Finset.filter_filter] at hsplit
    refine Eq.trans ?_ hsplit.symm
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ Finset.Subset.refl _, h⟩
    · exact fun h => h.2
end GlobalTheory
