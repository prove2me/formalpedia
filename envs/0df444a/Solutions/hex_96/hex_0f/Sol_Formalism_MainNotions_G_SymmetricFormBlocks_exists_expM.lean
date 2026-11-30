-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.exists_expM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:52:54.55632+00:00
-- url     : https://prove2.me/submissions/b2766dd5-62cc-4118-a1b2-7a5bbcb20ac8

import Definitions.hex_e3.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegFactNeZero
import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Theorems.hex_71.hex_ca.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_levels_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution : ∃ l ∈ levels G, expM p (r := r) G = padicValNat p (lvC (r := r) G l.1 l.2 * degFact G l.1 l.2) :=
  Finset.exists_mem_eq_sup (levels G) (levels_nonempty G)
    (fun l : (Fin G.T.t → ℕ) × ℕ => padicValNat p (lvC (r := r) G l.1 l.2 * degFact G l.1 l.2))
end Formalism.MainNotions.G.SymmetricFormBlocks
