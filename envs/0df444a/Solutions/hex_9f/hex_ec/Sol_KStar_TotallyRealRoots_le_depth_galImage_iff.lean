-- Prove2me | solution 1 for KStar.TotallyRealRoots.le_depth_galImage_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:50.21209+00:00
-- url     : https://prove2.me/submissions/fed4362b-d53d-48c3-99b6-07bf882a537c

import Definitions.hex_4e.hex_79.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalRoots
import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_8a.hex_bd.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDegree
import Theorems.hex_fc.hex_6a.Thm_KStar_TotallyRealRoots_eps_mem_princ_iff
import Theorems.hex_fd.hex_e2.Thm_KStar_TotallyRealRoots_le_nu_iff_pow_mem_princ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E]
private theorem mem_fixingSubgroup_adjoinRoots (m : ℕ) (g : Gal(AlgebraicClosure E/E)) :
    g ∈ (adjoinRoots E m).fixingSubgroup ↔ ∀ ζ : AlgebraicClosure E, ζ ^ m = 1 → g ζ = ζ := by
  constructor
  · intro hg ζ hζ
    exact (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg ζ
      (IntermediateField.subset_adjoin E _ hζ)
  · intro h
    have hle : adjoinRoots E m ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro ζ hζ
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      have : Subgroup.zpowers g ≤ MulAction.stabilizer Gal(AlgebraicClosure E/E) ζ := by
        rw [Subgroup.zpowers_le]
        exact h ζ hζ
      exact fun f hf => this hf
    exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers g)
private theorem comap_princ_eq [CharZero E] (n : ℕ) :
    (princ l n).comap (eps l E) = (adjoinRoots E (l ^ n)).fixingSubgroup := by
  ext g
  rw [Subgroup.mem_comap, eps_mem_princ_iff, mem_fixingSubgroup_adjoinRoots]
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E]
namespace KStar.TotallyRealRoots
theorem _root_.solution [CharZero E] (n : ℕ) :
    (n : ℕ∞) ≤ depth l (galImage l E) ↔
      ∀ ζ : AlgebraicClosure E, ζ ^ l ^ n = 1 → ζ ∈ adjoinRoots E l := by
  have h := comap_princ_eq (l := l) (E := E) 1
  rw [pow_one] at h
  rw [depth, le_nu_iff_pow_mem_princ]
  constructor
  · intro H ζ hζ
    rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoinRoots E l),
      IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [← h, Subgroup.mem_comap] at hg
    have := H (eps l E g) ⟨⟨g, rfl⟩, hg⟩
    rw [pow_one, eps_mem_princ_iff] at this
    exact this ζ hζ
  · rintro H u ⟨⟨g, rfl⟩, hg⟩
    rw [pow_one, eps_mem_princ_iff]
    intro ζ hζ
    have hg' : g ∈ (adjoinRoots E l).fixingSubgroup := by
      rw [← h]
      exact hg
    exact (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg' ζ (H ζ hζ)
end KStar.TotallyRealRoots
