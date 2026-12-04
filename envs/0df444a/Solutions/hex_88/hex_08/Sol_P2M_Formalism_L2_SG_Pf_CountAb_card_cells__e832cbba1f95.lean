-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_CountAb_card_cells__e832cbba1f95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:27:02.759379+00:00
-- url     : https://prove2.me/submissions/ad88cd05-2c28-460b-9d6a-049247ef4a93

import Mathlib
import Definitions.hex_2b.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CardCells
import Definitions.hex_fd.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IndexEqRelIndex
import Theorems.hex_4e.hex_f8.Thm_Formalism_L2_SG_Pf_CountAb_index_eq_relIndex
import Theorems.hex_00.hex_c6.Thm_Formalism_L2_SG_Pf_CountAb_card_cells


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CountAb
variable {G 𝒳 : Type} [Group G] [MulAction G 𝒳]
variable (W : 𝒳) (S N' K : Subgroup G) (π : G →* G) (g : G)
namespace Formalism.L2.SG.Pf.CountAb
theorem _root_.solution (hD : Data W S N' K π) :
    Nat.card (Quotient (cellRel W N' K g)) = ((Hs W K g).map π).relIndex (K ⊓ S) := (card_cells W S N' K π g hD).trans (index_eq_relIndex W S N' K π g hD)
end Formalism.L2.SG.Pf.CountAb
