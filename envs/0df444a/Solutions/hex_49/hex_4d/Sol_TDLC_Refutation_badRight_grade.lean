-- Prove2me | solution 1 for TDLC.Refutation.badRight_grade
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:27:32.298084+00:00
-- url     : https://prove2.me/submissions/b22cbbf8-eee4-47b3-9191-6808b8c32fd1

import Definitions.hex_a2.hex_c5.Def_TDLC_Solution
import Definitions.hex_db.hex_7c.Def_TDLC_Refutation
import Theorems.hex_76.hex_ad.Thm_TDLC_Refutation_pathGrade_embed
import Theorems.hex_62.hex_b7.Thm_TDLC_Refutation_pathGrade_concat
import Theorems.hex_91.hex_54.Thm_TDLC_Refutation_pathGrade_ap
import Theorems.hex_46.hex_f6.Thm_TDLC_Refutation_grade_constantBeta
import Theorems.hex_f9.hex_5b.Thm_TDLC_Path_parity_ap
import Theorems.hex_8f.hex_ab.Thm_TDLC_Path_parity_concat
import Theorems.hex_49.hex_69.Thm_TDLC_Path_parity_inv
import Theorems.hex_cb.hex_85.Thm_TDLC_Path_parity_lEmbed
import Theorems.hex_54.hex_de.Thm_TDLC_bxor_false_left
import Theorems.hex_b8.hex_d6.Thm_TDLC_bxor_false_right
import Theorems.hex_0e.hex_1f.Thm_TDLC_bxor_self
attribute [local simp] TDLC.Path.parity_ap
attribute [local simp] TDLC.Path.parity_concat
attribute [local simp] TDLC.Path.parity_inv
attribute [local simp] TDLC.Path.parity_lEmbed
attribute [local simp] TDLC.bxor_false_left
attribute [local simp] TDLC.bxor_false_right
attribute [local simp] TDLC.bxor_self



set_option autoImplicit true
open TDLC TDLC.Refutation
universe u v
variable {G : Type v} (g : GroupData G) (mark : Marker.{u})
namespace TDLC.Refutation
theorem _root_.solution : pathGrade dihedral diagonalMarker badRight valuation = 2 := by
  simp only [badRight, testPath, testStep, badFamily, pathGrade_concat,
    pathGrade_ap, pathGrade_embed]
  change dMul (grade dihedral diagonalMarker (Step.beta (fun _ : Fin 3 => 0) 1) valuation)
    (grade dihedral diagonalMarker (Step.beta (fun _ : Fin 3 => 0) 2) valuation) = 2
  rw [grade_constantBeta, grade_constantBeta]
  decide
end TDLC.Refutation
