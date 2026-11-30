-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.sk_ycond_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:39:27.801851+00:00
-- url     : https://prove2.me/submissions/ac73148c-33ae-43b1-9f1a-8846d2f9cbb7

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport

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
open MvPolynomial Finset Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] {p : ℕ} [Fact p.Prime] (f : KK O →+ ℚ_[p])
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {N r : ℕ} [NeZero r] (LL : ChainLetters N) (j : ℕ) (Mt : WithTop ℤ) :
    Formalism.MainNotions.G.YCond (KK O) (r := r) LL j Mt ≤
      restrictSupport (KK O) {m : Fin N × Fin r →₀ ℕ | ((chWt LL j 0 m : ℤ) : WithTop ℤ) ≤ Mt} :=
  sSup_le fun _ hS => hS.1
end Formalism.MainNotions.G.SymmetricFormBlocks
