-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.prod_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:27:04.706927+00:00
-- url     : https://prove2.me/submissions/ddfe231e-16fe-4b3f-a500-e0977fdbabf4

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {M : Type*} [CommMonoid M] (s : ℕ) [NeZero s] (hs : 0 < s) (f : ℤ_[l] → M) :
    ∏ δ : rootsOfUnity s ℤ_[l], f ((δ : ℤ_[l]ˣ) : ℤ_[l]) =
      ∏ ω ∈ Polynomial.nthRootsFinset s (1 : ℤ_[l]), f ω := by
  rw [← Finset.prod_image (f := f) (s := Finset.univ)
    (g := fun δ : rootsOfUnity s ℤ_[l] => ((δ : ℤ_[l]ˣ) : ℤ_[l]))
    (by intro δ _ ε _ h; exact Subtype.ext (Units.ext h))]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Polynomial.mem_nthRootsFinset hs]
  constructor
  · rintro ⟨δ, rfl⟩
    have h1 := δ.2
    rw [mem_rootsOfUnity] at h1
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  · intro hx
    have hu : IsUnit x := IsUnit.of_pow_eq_one hx hs.ne'
    refine ⟨⟨hu.unit, ?_⟩, rfl⟩
    rw [mem_rootsOfUnity]; apply Units.ext; simp [hx]
end DualFramesAlt.eigenRingInvariants
