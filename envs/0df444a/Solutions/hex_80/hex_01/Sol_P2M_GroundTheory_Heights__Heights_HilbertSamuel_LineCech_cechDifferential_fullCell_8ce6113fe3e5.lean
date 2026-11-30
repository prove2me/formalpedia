-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechDifferential_fullCell_8ce6113fe3e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:40:17.243705+00:00
-- url     : https://prove2.me/submissions/fc50de93-19f7-459c-8c5b-fe2f48e8d6f4

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_c0.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_faceSign_zero_df65afd947d4
import Theorems.hex_7a.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_faceSign_one_58ae623978d2
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S L) M]
    (w : KH.CechC S L M 0) :
    KH.cechD S L M 0 w c01 = KH.cellRes S M (face 0).1 c01.1 (w (face 0)) -
      KH.cellRes S M (face 1).1 c01.1 (w (face 1)) := by
  simp only [KH.cechD, LinearMap.pi_apply]
  rw [Fintype.sum_unique]
  erw [Fin.sum_univ_two]
  have h0 : (∀ (l : Unit), (Function.update c01.1 default ((c01.1 default).erase 0) l).Nonempty) ∧
      ∑ l, ((Function.update c01.1 default ((c01.1 default).erase 0) l).card - 1) = 0 := face_isCell 0
  have h1 : (∀ (l : Unit), (Function.update c01.1 default ((c01.1 default).erase 1) l).Nonempty) ∧
      ∑ l, ((Function.update c01.1 default ((c01.1 default).erase 1) l).card - 1) = 0 := face_isCell 1
  rw [LinearMap.add_apply]
  split_ifs with g0 g1 g1
  · change KH.faceSign (ι := L) c01.1 default 0 • KH.cellRes S M (face 0).1 c01.1 (w (face 0)) +
        KH.faceSign (ι := L) c01.1 default 1 • KH.cellRes S M (face 1).1 c01.1 (w (face 1)) = _
    rw [faceSign_zero, faceSign_one, one_smul, neg_smul, one_smul, ← sub_eq_add_neg]
  all_goals first | exact absurd h0 ‹_› | exact absurd h1 ‹_›
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
