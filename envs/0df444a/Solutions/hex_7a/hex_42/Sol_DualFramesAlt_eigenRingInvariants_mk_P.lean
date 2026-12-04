-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.mk_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:55:57.319488+00:00
-- url     : https://prove2.me/submissions/bb953124-a828-4dbc-bb31-c772203ddca0

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_ac.hex_bb.Thm_DualFramesAlt_eigenRingInvariants_mk_prod_brk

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
theorem _root_.solution {s : ℕ} {ζ : O} (hζ : IsPrimitiveRoot ζ l) :
    Ideal.Quotient.mk (Ia (ζ - 1)) (toO (piP l s)) = Ideal.Quotient.mk (Ia (ζ - 1)) (C (vp l s ζ)) := by
  unfold piP vp
  exact mk_prod_brk (by ring) hζ _
end DualFramesAlt.eigenRingInvariants
