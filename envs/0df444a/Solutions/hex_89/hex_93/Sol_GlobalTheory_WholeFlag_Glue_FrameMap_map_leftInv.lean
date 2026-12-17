-- Prove2me | solution 1 for GlobalTheory.WholeFlag.Glue.FrameMap.map_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:04.559383+00:00
-- url     : https://prove2.me/submissions/43041c07-f0b8-43bd-805e-9ceee5ab7e4d

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameLeftInvMap
import Theorems.hex_e3.hex_89.Thm_GlobalTheory_WholeFlag_Glue_FrameMap_map_inv
import Theorems.hex_54.hex_d6.Thm_GlobalTheory_WholeFlag_Glue_FrameMap_map_rowSel
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_WholeFlag_Glue_FrameMap_leftInv_eq
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.Glue.FrameMap
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
namespace GlobalTheory.WholeFlag.Glue.FrameMap
theorem _root_.solution {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) R) (τ : Fin g → Fin (g + g))
    (h : IsUnit (rowSel τ * U : Matrix (Fin g) (Fin g) R).det) :
    (leftInv U τ).map f = leftInv (U.map f) τ := by
  have e : (rowSel τ * U : Matrix (Fin g) (Fin g) R).map f
      = (rowSel τ * U.map f : Matrix (Fin g) (Fin g) R') := by
    rw [← map_rowSel f τ]
    exact Matrix.map_mul
  rw [leftInv_eq, leftInv_eq, Matrix.map_mul, map_inv f _ h, e, map_rowSel]
end GlobalTheory.WholeFlag.Glue.FrameMap
