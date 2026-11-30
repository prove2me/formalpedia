-- Prove2me | solution 1 for PositivityTheory.ThKR.Mp.impl_UU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T12:52:45.71594+00:00
-- url     : https://prove2.me/submissions/f5380d9f-00aa-4184-be9a-ba60868e9284

import Definitions.hex_39.hex_8f.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_ContinuousPair
import Definitions.hex_95.hex_0c.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_MetaplecticUnipotentBlockSecondDiag
import Theorems.hex_37.hex_14.Thm_PositivityTheory_ThKR_Mp_metaplectic_unipotent_block_first_diag
import Theorems.hex_ec.hex_5e.Thm_PositivityTheory_ThKR_Mp_metaplectic_unipotent_block_upper
import Theorems.hex_23.hex_29.Thm_PositivityTheory_ThKR_Mp_metaplectic_unipotent_block_lower
import Theorems.hex_be.hex_19.Thm_PositivityTheory_ThKR_Mp_metaplectic_unipotent_block_second_diag
import Theorems.hex_9e.hex_7d.Thm_PositivityTheory_ThKR_Mp_intw_UU
import Theorems.hex_ac.hex_92.Thm_PositivityTheory_ThKR_LL_Intw_mul
import Theorems.hex_21.hex_39.Thm_PositivityTheory_ThKR_LL_Iso_mul
import Theorems.hex_68.hex_c3.Thm_PositivityTheory_ThKR_LL_LD_mul
import Theorems.hex_ca.hex_cc.Thm_PositivityTheory_ThKR_LL_iso_fou
import Theorems.hex_31.hex_94.Thm_PositivityTheory_ThKR_LL_iso_fouInv
import Theorems.hex_25.hex_c2.Thm_PositivityTheory_ThKR_LL_iso_ph
import Theorems.hex_d8.hex_38.Thm_PositivityTheory_ThKR_LL_pPart_mulVec
import Theorems.hex_8c.hex_30.Thm_PositivityTheory_ThKR_LL_qPart_mulVec
import Theorems.hex_3c.hex_c9.Thm_PositivityTheory_ThKR_LL_rhoFun_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil PositivityTheory.ThKF.E Filter Topology PositivityTheory.ThKR.LL LineDeriv
open scoped Real RealInnerProductSpace FourierTransform
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Mp
variable {l : Type} [Fintype l] [DecidableEq l]
namespace PositivityTheory.ThKR.Mp
theorem _root_.solution {S : Matrix l l ℝ} (hS : S.IsSymm) (t : ℝ) :
    Impl (fun w => nn S t *ᵥ w) (UU S t).toLinearMap :=
  ⟨fun f => (iso_fou.mul ((iso_ph _).mul iso_fouInv)) f, fun w f g hg => by
    have := intw_UU hS t (pPart w) (qPart w) f g hg
    rw [rhoFun_eq, pPart_mulVec, qPart_mulVec, metaplectic_unipotent_block_first_diag,
      metaplectic_unipotent_block_upper, metaplectic_unipotent_block_lower, metaplectic_unipotent_block_second_diag]
    simpa using this⟩
end PositivityTheory.ThKR.Mp
