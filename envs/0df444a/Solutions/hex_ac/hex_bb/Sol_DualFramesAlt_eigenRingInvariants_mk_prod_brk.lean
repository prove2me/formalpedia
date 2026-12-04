-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.mk_prod_brk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:21:05.675099+00:00
-- url     : https://prove2.me/submissions/40712af4-9504-4f91-b2eb-6c98c55435ca

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_89.hex_b8.Thm_DualFramesAlt_eigenRingInvariants_mk_brk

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
theorem _root_.solution (haζ : 1 + a = ζ) (hζ : IsPrimitiveRoot ζ l) (S : Finset ℤ_[l]) :
    Ideal.Quotient.mk (Ia a) (toO (∏ ω ∈ S, brk l ω)) =
      Ideal.Quotient.mk (Ia a) (C (∏ ω ∈ S, (ζ ^ (PadicInt.toZMod ω).val - 1))) := by
  simp only [map_prod]
  exact Finset.prod_congr rfl (fun ω _ => mk_brk haζ hζ ω)
end DualFramesAlt.eigenRingInvariants
