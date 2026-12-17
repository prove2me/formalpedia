-- Prove2me | solution 1 for GlobalTheory.WholeFlag.Glue.fullFrame_leftInv_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:58:50.467545+00:00
-- url     : https://prove2.me/submissions/a7ed3507-77d9-4ddb-b830-2c39025789da

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameLeftInvMap
import Theorems.hex_e3.hex_89.Thm_GlobalTheory_WholeFlag_Glue_FrameMap_map_inv
import Theorems.hex_1c.hex_7f.Thm_GlobalTheory_WholeFlag_Glue_FrameMap_map_antiDiag
import Theorems.hex_89.hex_93.Thm_GlobalTheory_WholeFlag_Glue_FrameMap_map_leftInv
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a3.hex_2f.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_left
import Theorems.hex_2f.hex_94.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_right
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WholeFlag.Glue.fullFrame_left
attribute [local simp] GlobalTheory.WholeFlag.Glue.fullFrame_right



set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
namespace GlobalTheory.WholeFlag.Glue
theorem _root_.solution : ∀ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : ℕ}
    (U : Matrix (Fin (g + g)) (Fin g) R) (J : Matrix (Fin (g + g)) (Fin (g + g)) R) (τ : Fin g → Fin (g + g)),
    IsUnit J.det → IsUnit (rowSel τ * U : Matrix (Fin g) (Fin g) R).det →
    (fullFrame U J (leftInv U τ)).map f = fullFrame (U.map f) (J.map f) (leftInv (U.map f) τ) := by
  intro R R' _ _ f g U J τ hJ hU
  ext r c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c
  · rw [Matrix.map_apply, fullFrame_left, fullFrame_left, Matrix.map_apply]
  · rw [Matrix.map_apply, fullFrame_right, fullFrame_right, ← FrameMap.map_inv f J hJ,
      ← FrameMap.map_leftInv f U τ hU, ← FrameMap.map_antiDiag f g, ← Matrix.transpose_map, ← Matrix.map_mul,
      ← Matrix.map_mul, Matrix.map_apply]
end GlobalTheory.WholeFlag.Glue
