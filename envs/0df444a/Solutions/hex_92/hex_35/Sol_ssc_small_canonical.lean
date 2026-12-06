-- Prove2me | solution 1 for ssc_small_canonical
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:47.681222+00:00
-- url     : https://prove2.me/submissions/eb0d88e7-0e91-41aa-a5c9-bdcf5222232c

import Theorems.hex_91.hex_8d.Thm_ssc_index_weights
import Mathlib.Algebra.Order.BigOperators.Group.Finset


theorem solution {n m k ell : ℕ} (sets : Fin m → Finset (Fin n)) (hk : ∀ i, (sets i).card ≤ k)
    (K : Ssc.Family m) (hK : ∀ S ∈ K, Ssc.canonical sets S) :
    (Ssc.small K ell).card ≤ (Finset.range (k*ell+1)).sum (fun r => n.choose r) := by
  classical
  let B := Ssc.small K ell
  let U : Finset (Fin n) := Finset.univ
  let slices := (Finset.range (k*ell+1)).biUnion (fun r => U.powersetCard r)
  have inj : Set.InjOn (Ssc.covered sets) (B : Set (Finset (Fin m))) := by
    intro S hs T ht heq
    apply (ssc_index_weights m).1
    exact Nat.le_antisymm ((hK S (Finset.mem_filter.mp hs).1) T heq.symm)
      ((hK T (Finset.mem_filter.mp ht).1) S heq)
  have incl : B.image (Ssc.covered sets) ⊆ slices := by
    intro X hX
    obtain ⟨S, hs, rfl⟩ := Finset.mem_image.mp hX
    have size : (Ssc.covered sets S).card ≤ k * ell := by
      calc
        _ ≤ S.card*k := Finset.card_biUnion_le_card_mul S sets k (fun i _ => hk i)
        _ ≤ ell*k := Nat.mul_le_mul_right k (Finset.mem_filter.mp hs).2
        _ = _ := Nat.mul_comm _ _
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le size),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  calc
    B.card = (B.image (Ssc.covered sets)).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ slices.card := Finset.card_le_card incl
    _ ≤ (Finset.range (k*ell+1)).sum (fun r => (U.powersetCard r).card) :=
      Finset.card_biUnion_le
    _ = _ := by simp [U, Finset.card_powersetCard]
