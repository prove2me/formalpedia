-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.vp_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:36.572866+00:00
-- url     : https://prove2.me/submissions/5ea853f9-9873-4832-b1c9-bbb513c3aa06

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_dc.hex_d9.Thm_DualFramesAlt_eigenRingInvariants_val_pos_of_pow
import Theorems.hex_f2.hex_03.Thm_DualFramesAlt_eigenRingInvariants_val_lt
import Theorems.hex_47.hex_ce.Thm_DualFramesAlt_eigenRingInvariants_s_bounds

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {s e : ℕ} (hes : e * s = l - 1) {ζ : O} (hζ : IsPrimitiveRoot ζ l) :
    vp l s ζ ≠ 0 := by
  have hs0 := (s_bounds hes).1
  unfold vp
  rw [Finset.prod_ne_zero_iff]
  intro ω hω
  have hω' : ω ^ s = 1 := (Polynomial.mem_nthRootsFinset hs0 (1 : ℤ_[l])).mp hω
  exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (val_pos_of_pow hs0 hω').ne' (val_lt ω))
end DualFramesAlt.eigenRingInvariants
