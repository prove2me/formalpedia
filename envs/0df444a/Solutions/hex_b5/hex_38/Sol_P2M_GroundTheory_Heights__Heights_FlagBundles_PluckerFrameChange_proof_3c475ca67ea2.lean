-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_PluckerFrameChange_proof_3c475ca67ea2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:29:24.456262+00:00
-- url     : https://prove2.me/submissions/ea03cdb0-50d9-4d6d-8616-f5c91f38773f

import Mathlib
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4a.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PPluckerFrameChange
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_d8.hex_58.Thm_GroundTheory_PAdicHodge_det_mul_eq_sum_minors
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Matrix Finset
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace PluckerFrameChange
theorem _root_.solution : PluckerFrameChange.Statement := by
  classical
  intro R _ l N V g I hI
  have hmul : (V * g).submatrix id (I.orderEmbOfFin hI) =
      V * g.submatrix id (I.orderEmbOfFin hI) := by
    ext i j; simp [Matrix.mul_apply]
  have hL : pluckerCoord (V * g) I =
      ∑ s : GroundTheory.PAdicHodge.KSubset N l,
        (V.submatrix id s.emb).det *
          ((g.submatrix id (I.orderEmbOfFin hI)).submatrix s.emb id).det := by
    rw [pluckerCoord, dif_pos hI, hmul, GroundTheory.PAdicHodge.det_mul_eq_sum_minors]
  rw [hL, Finset.sum_subtype (Finset.powersetCard l (Finset.univ : Finset (Fin N)))
    (p := fun J : Finset (Fin N) => J.card = l) (fun J => Finset.mem_powersetCard_univ)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 : s.1.card = l ∧ I.card = l := ⟨s.2, hI⟩
  rw [pluckerCoord, dif_pos s.2, minorOn, dif_pos h2]
  rfl
end PluckerFrameChange
end GroundTheory.Heights₂.Heights.FlagBundles
