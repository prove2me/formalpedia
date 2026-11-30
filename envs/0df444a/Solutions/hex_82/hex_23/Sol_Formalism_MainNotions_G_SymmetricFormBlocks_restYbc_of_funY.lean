-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restYbc_of_funY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:54:13.276442+00:00
-- url     : https://prove2.me/submissions/c8efb1e9-2346-4f53-b008-18dfc592791c

import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Theorems.hex_15.hex_7b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restClear_proved
import Theorems.hex_8d.hex_91.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restYbc_of
import Theorems.hex_fd.hex_76.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDecomp_proved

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
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (hF : RestFunY) : RestYbc := restYbc_of hF restDecomp_proved restClear_proved
end Formalism.MainNotions.G.SymmetricFormBlocks
