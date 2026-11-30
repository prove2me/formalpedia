-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_SymmetricFormBlocks_X_mul_monomial__e66f428a65ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:10:42.46362+00:00
-- url     : https://prove2.me/submissions/1f426fbc-3c45-49e2-bb1c-2053eb303d61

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
variable {K L σ : Type} [CommRing K] [CommRing L] (f : K →+ L)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (v : σ) (n : σ →₀ ℕ) (c : K) :
    (X v : MvPolynomial σ K) * monomial n c = monomial (Finsupp.single v 1 + n) c := by
  rw [X, monomial_mul, one_mul]
end Formalism.MainNotions.G.SymmetricFormBlocks
