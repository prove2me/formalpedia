-- Prove2me | solution 1 for GlobalTheory.WholeFlag.Glue.isUnit_det_fullFrame_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:53:01.150382+00:00
-- url     : https://prove2.me/submissions/fbfdbaeb-227f-4797-aed0-ab289a40300e

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_22.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetNeZero
import Definitions.hex_f7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetIsUnitOfIsotropic
import Theorems.hex_07.hex_32.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_map_of_isUnit_det_local
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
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
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a4.hex_e4.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_det_ne_zero_field
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
namespace GlobalTheory.WholeFlag.Glue
theorem _root_.solution : ∀ {R : Type} [CommRing R] [IsLocalRing R] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) R) (J : Matrix (Fin (g + g)) (Fin (g + g)) R) (τ : Fin g → Fin (g + g)), IsUnit J.det → IsUnit (rowSel τ * U : Matrix (Fin g) (Fin g) R).det → (∀ i k, (U.transpose * J * U) i k ∈ IsLocalRing.maximalIdeal R) → IsUnit (fullFrame U J (leftInv U τ)).det := by
  intro R _ _ g U J τ hJ hU hiso
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply,
    fullFrame_map_of_isUnit_det_local _ _ _ _ hJ]
  apply fullFrame_det_ne_zero_field
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hJ.map _
  · rw [← Matrix.map_mul]
    have h : leftInv U τ * U = 1 := by
      have h0 : leftInv U τ = (rowSel τ * U : Matrix (Fin g) (Fin g) R)⁻¹ *
          (rowSel τ : Matrix (Fin g) (Fin (g + g)) R) := rfl
      rw [h0, Matrix.mul_assoc]
      exact Matrix.nonsing_inv_mul _ hU
    rw [h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    ext i k
    rw [Matrix.map_apply, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff]
    exact hiso i k
end GlobalTheory.WholeFlag.Glue
