-- Prove2me | solution 1 for MarkovScattering.WordGeometry.affine_section
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:48:04.535297+00:00
-- url     : https://prove2.me/submissions/92b9f79a-53b9-48b1-a8a7-d41019196154

import Definitions.hex_d5.hex_11.Def_MarkovScattering_AffineWordKernel
open scoped BigOperators
open MarkovScattering MarkovScattering.WordGeometry MarkovScattering.WordChain
namespace MarkovScattering.WordChain
variable {m : ℕ}
theorem exists_letters (S : Finset (Fin m)) (hS : S ≠ Finset.univ) :
    ∃ w : State m, letters w = S := by
  have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hS⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  exact ⟨⟨S.toList, S.nodup_toList, by simpa using hc⟩, S.toList_toFinset⟩
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem slacks_nonneg (D : Finset (Fin m) → K) (C : K) (hC : 0 < C)
    (hQ : ∀ w v, 0 ≤ kernel D C w v) (S : Finset (Fin m))
    (hS : S.Nonempty) (hproper : S ≠ Finset.univ) : 0 ≤ D S := by
  obtain ⟨w, hw⟩ := exists_letters S hproper
  have hn : w.val ≠ [] := by
    intro hn
    have he : letters w = ∅ := by simp [letters, hn]
    exact hS.ne_empty (hw.symm.trans he)
  have h := hQ w (parent w)
  rw [kernel_erase D C (parent_child w hn)] at h
  unfold eraseRate at h
  rw [hw] at h
  have hm : (0 : K) < (m : K) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt w.property.2)
  simpa only [zero_mul] using (le_div_iff₀ (mul_pos hm hC)).mp h
end MarkovScattering.WordChain
namespace MarkovScattering.WordGeometry
variable {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] 
theorem interval_nonneg_iff (D : Finset (Fin m) → K)
    (hAdditive : AdditiveOn (lineGraph m) D Finset.univ) :
    (∀ S, S.Nonempty → S ≠ Finset.univ → Interval S → 0 ≤ D S) ↔
      (∀ S, S.Nonempty → S ≠ Finset.univ → 0 ≤ D S) :=
  ⟨all_proper_of_intervals D (0 ≤ ·) hAdditive (fun _ _ => add_nonneg),
    fun h S hn hp _ => h S hn hp⟩
theorem kernel_nonneg_iff_region (c : Finset (Fin m) → K) (y : Fin m → K) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∑ a, y a = scale c) :
    (∀ w v, 0 ≤ WordChain.kernel (slack c y) (scale c) w v) ↔ InRegion c y := by
  have hC := scale_pos c hm hc
  constructor
  · intro hQ S hn hp _
    exact WordChain.slacks_nonneg _ _ hC hQ S hn hp
  · intro hR w v
    exact WordChain.kernel_nonneg _ _ hC
      ((interval_nonneg_iff _ (slack_additive c y)).mp hR)
      (fun S _ _ => slack_upper_of_region c y hm (fun I hI => (hc I hI).le) hsum hR S)
      w v
end MarkovScattering.WordGeometry
theorem solution {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (c : Finset (Fin m) → K) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ((slice c).map (affineKernel c) : Set (State m → State m → K)) ∩ stochasticRegion m =
      affineKernel c '' {y | y ∈ slice c ∧ InRegion c y} := by
  ext Q
  constructor
  · rintro ⟨hImage, hStochastic, _⟩
    obtain ⟨y, hy, rfl⟩ := AffineSubspace.mem_map.mp hImage
    exact ⟨y, ⟨hy, (kernel_nonneg_iff_region c y hm hc ((mem_slice c y).mp hy)).mp
      hStochastic⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hR⟩, rfl⟩
    exact ⟨AffineSubspace.mem_map_of_mem _ hy,
      (kernel_nonneg_iff_region c y hm hc ((mem_slice c y).mp hy)).mpr hR,
      kernel_sum _ _⟩
