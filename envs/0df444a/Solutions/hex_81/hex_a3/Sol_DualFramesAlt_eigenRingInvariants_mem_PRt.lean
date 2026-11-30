-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.mem_PRt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:03:53.562612+00:00
-- url     : https://prove2.me/submissions/173e4fa4-e921-4a0a-9b67-09d04f9b2c69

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {z : O} : z ∈ PRt l O ↔ IsPrimitiveRoot z l := by
  simp only [PRt, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_nthRoots hl.out.pos]
  exact ⟨fun h => h.2, fun h => ⟨h.pow_eq_one, h⟩⟩
end DualFramesAlt.eigenRingInvariants
