-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.mk_brk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:09:36.686693+00:00
-- url     : https://prove2.me/submissions/28f19d00-f938-4754-b89c-909043e4fe3b

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_1e.hex_0b.Thm_DualFramesAlt_eigenRingInvariants_mk_bin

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
theorem _root_.solution (haζ : 1 + a = ζ) (hζ : IsPrimitiveRoot ζ l) (ω : ℤ_[l]) :
    Ideal.Quotient.mk (Ia a) (toO (brk l ω)) =
      Ideal.Quotient.mk (Ia a) (C (ζ ^ (PadicInt.toZMod ω).val - 1)) := by
  unfold brk
  rw [map_sub, map_sub, mk_bin haζ hζ ω]
  simp
end DualFramesAlt.eigenRingInvariants
