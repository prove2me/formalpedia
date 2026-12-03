-- Prove2me | solution 1 for QCollLB.claim_6_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T22:21:01.779701+00:00
-- url     : https://prove2.me/submissions/160706f5-a166-4b02-aa2e-00b8c33bcb2f

import Mathlib
import Definitions.hex_1e.hex_c7.Def_QCollLB_OneRound
import Definitions.hex_ff.hex_68.Def_QCollLB_Buckets

namespace QCollLB

 
theorem _root_.solution {n N q k : ℕ} (hk : 2 ≤ k) (ι : Fin N ↪ ZMod q) (b : Fin n → Fin N)
    (hb : IsBucketMap k b) (π : Equiv.Perm (Fin n)) (ρ : Finset (Fin n)) (hρ : ρ.card = k) :
    IsKCollision k (xPi ι b π) ρ ↔ IsBucketFind k b π ρ := by
  constructor
  · intro h
    obtain ⟨hcard, hconst⟩ := h
    have hne : ρ.Nonempty := by
      rcases Finset.eq_empty_or_nonempty ρ with h0 | h0
      · rw [h0, Finset.card_empty] at hcard; omega
      · exact h0
    obtain ⟨i0, hi0⟩ := hne
    refine ⟨hcard, b (π i0), ?_⟩
    have himg : (ρ.image π).card = k := by
      rw [Finset.card_image_of_injective ρ (Equiv.injective π), hcard]
    have hcardbucket : (bucket b (b (π i0))).card = k := hb (b (π i0))
    have hsub : ρ.image π ⊆ bucket b (b (π i0)) := by
      intro u hu
      simp only [Finset.mem_image] at hu
      obtain ⟨j, hj, rfl⟩ := hu
      have hval : ι (b (π j)) = ι (b (π i0)) := by
        simpa [xPi] using hconst j hj i0 hi0
      simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ι.injective hval
    exact Finset.eq_of_subset_of_card_le hsub (by rw [himg, hcardbucket])
  · intro h
    obtain ⟨hcard, y, himg⟩ := h
    refine ⟨hcard, fun i hi j hj => ?_⟩
    have h1 : π i ∈ ρ.image π := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have h2 : π j ∈ ρ.image π := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [himg] at h1 h2
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simpa [xPi] using congrArg ι (h1.trans h2.symm)


end QCollLB