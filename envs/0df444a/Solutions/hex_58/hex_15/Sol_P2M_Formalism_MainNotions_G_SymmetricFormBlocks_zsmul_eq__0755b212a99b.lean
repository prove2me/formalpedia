-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_SymmetricFormBlocks_zsmul_eq__0755b212a99b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:55.599941+00:00
-- url     : https://prove2.me/submissions/6d933a5f-2e52-4468-9944-6f33b20433dd

import Definitions.hex_b0.hex_e7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
import Definitions.hex_ea.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthSplitOfMin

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
open MvPolynomial
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {p : ℕ} [Fact p.Prime] {σ : Type} (c : ℤ_[p]) (u : MvPolynomial σ ℚ_[p]) :
    c • u = (c : ℚ_[p]) • u := rfl
end Formalism.MainNotions.G.SymmetricFormBlocks
