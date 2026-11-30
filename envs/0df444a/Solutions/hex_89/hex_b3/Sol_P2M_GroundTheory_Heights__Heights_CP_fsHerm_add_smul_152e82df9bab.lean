-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_fsHerm_add_smul_152e82df9bab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:55:30.504821+00:00
-- url     : https://prove2.me/submissions/bc77afcd-5b5b-4c23-bc3c-ea5df850bc02

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Theorems.hex_2c.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_add_left_6315f407dcd2
import Theorems.hex_98.hex_90.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_add_right_42ab0b262401
import Theorems.hex_4e.hex_44.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_smul_left_423bec6ec51b
import Theorems.hex_1a.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_smul_right_a41622698a98
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (p V W : Fin (N + 1) → ℂ) (a b : ℂ) :
    fsHerm p (V + a • p) (W + b • p) = fsHerm p V W := by
  simp only [fsHerm, hpair_add_left, hpair_add_right, hpair_smul_left, hpair_smul_right]
  congr 1
  ring
end GroundTheory.Heights₂.Heights.CP
