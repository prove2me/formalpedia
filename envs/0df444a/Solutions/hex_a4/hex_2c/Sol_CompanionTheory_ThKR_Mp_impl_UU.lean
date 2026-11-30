-- Prove2me | solution 1 for CompanionTheory.ThKR.Mp.impl_UU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T23:48:21.777409+00:00
-- url     : https://prove2.me/submissions/5a638820-6bc5-464b-a91b-a0d4c634d985

import Definitions.hex_7f.hex_1b.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_MetaplecticRepresentation_ContinuousOm
import Definitions.hex_a4.hex_0b.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_MetaplecticRepresentation_MetaplecticUnipotentBlockSecondDiag
import Theorems.hex_db.hex_c7.Thm_CompanionTheory_ThKR_Mp_metaplectic_unipotent_block_first_diag
import Theorems.hex_f1.hex_9f.Thm_CompanionTheory_ThKR_Mp_metaplectic_unipotent_block_upper
import Theorems.hex_58.hex_45.Thm_CompanionTheory_ThKR_Mp_metaplectic_unipotent_block_lower
import Theorems.hex_31.hex_2f.Thm_CompanionTheory_ThKR_Mp_metaplectic_unipotent_block_second_diag
import Theorems.hex_96.hex_a3.Thm_CompanionTheory_ThKR_Mp_intw_UU
import Theorems.hex_18.hex_05.Thm_CompanionTheory_ThKR_LL_Intw_mul
import Theorems.hex_98.hex_5f.Thm_CompanionTheory_ThKR_LL_Iso_mul
import Theorems.hex_63.hex_ba.Thm_CompanionTheory_ThKR_LL_LD_mul
import Theorems.hex_91.hex_3d.Thm_CompanionTheory_ThKR_LL_iso_fou
import Theorems.hex_fb.hex_37.Thm_CompanionTheory_ThKR_LL_iso_fouInv
import Theorems.hex_fc.hex_0e.Thm_CompanionTheory_ThKR_LL_iso_ph
import Theorems.hex_db.hex_ca.Thm_CompanionTheory_ThKR_LL_pPart_mulVec
import Theorems.hex_08.hex_d5.Thm_CompanionTheory_ThKR_LL_qPart_mulVec
import Theorems.hex_c2.hex_4b.Thm_CompanionTheory_ThKR_LL_rhoFun_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil CompanionTheory.ThKF.E Filter Topology CompanionTheory.ThKR.LL LineDeriv
open scoped Real RealInnerProductSpace FourierTransform
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Mp
variable {l : Type} [Fintype l] [DecidableEq l]
namespace CompanionTheory.ThKR.Mp
theorem _root_.solution {S : Matrix l l ℝ} (hS : S.IsSymm) (t : ℝ) :
    Impl (fun w => nn S t *ᵥ w) (UU S t).toLinearMap :=
  ⟨fun f => (iso_fou.mul ((iso_ph _).mul iso_fouInv)) f, fun w f g hg => by
    have := intw_UU hS t (pPart w) (qPart w) f g hg
    rw [rhoFun_eq, pPart_mulVec, qPart_mulVec, metaplectic_unipotent_block_first_diag,
      metaplectic_unipotent_block_upper, metaplectic_unipotent_block_lower, metaplectic_unipotent_block_second_diag]
    simpa using this⟩
end CompanionTheory.ThKR.Mp
