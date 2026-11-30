-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.bePhi_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:48:37.267848+00:00
-- url     : https://prove2.me/submissions/e6e037f2-bcd4-4b9b-9da6-b1ecf28d5699

import Definitions.hex_a2.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MfacMapDomainAdd
import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
import Theorems.hex_6e.hex_46.Thm_Formalism_GM_ProjS_fockK_smul_left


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
open MvPolynomial Finset Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (j : Fin G.T.t → ℕ) (jp : ℕ) (c : ℚ_[p]) (u v : MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p]) :
    bePhi p (r := r) G j jp (c • u) v = c * bePhi p (r := r) G j jp u v := by
  unfold bePhi
  rw [map_smul, fockK_smul_left, mul_div_assoc]
end Formalism.MainNotions.G.SymmetricFormBlocks
