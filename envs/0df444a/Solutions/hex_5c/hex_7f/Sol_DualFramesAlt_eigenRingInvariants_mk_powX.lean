-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.mk_powX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:38:18.159748+00:00
-- url     : https://prove2.me/submissions/48dcd033-82cc-457b-a852-06d8113c88d5

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_d9.hex_b2.Thm_DualFramesAlt_eigenRingInvariants_mk_onX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O] {a ζ : O}
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution (haζ : 1 + a = ζ) (n : ℕ) :
    Ideal.Quotient.mk (Ia a) ((1 + X) ^ n) = Ideal.Quotient.mk (Ia a) (C (ζ ^ n)) := by
  simp only [map_pow, mk_onX haζ]
end DualFramesAlt.eigenRingInvariants
