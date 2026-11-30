-- Prove2me | solution 1 for GlobalTheory.T.pairSeqDoubleComplex_boundary_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:33.055145+00:00
-- url     : https://prove2.me/submissions/c4c3cdb2-7a5c-446a-8098-72b4f2b74a67

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_13.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
import Definitions.hex_31.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqDoubleComplexBoundaryRelations
import Theorems.hex_76.hex_27.Thm_GlobalTheory_SeqCx_DblBd_single_eq_smul
import Theorems.hex_37.hex_f7.Thm_GlobalTheory_SeqCx_DblBd_hbd_single
import Theorems.hex_13.hex_29.Thm_GlobalTheory_SeqCx_DblBd_vbd_single
import Theorems.hex_51.hex_4b.Thm_GlobalTheory_SeqCx_DblBd_hbd_mapDomain
import Theorems.hex_21.hex_95.Thm_GlobalTheory_SeqCx_DblBd_vbd_mapDomain
import Theorems.hex_cf.hex_46.Thm_GlobalTheory_SeqCx_DblBd_hbd_hbd
import Theorems.hex_d6.hex_f8.Thm_GlobalTheory_SeqCx_DblBd_vbd_vbd
import Theorems.hex_43.hex_3b.Thm_GlobalTheory_SeqCx_DblBd_hbd_vbd
import Theorems.hex_01.hex_f3.Thm_GlobalTheory_SeqCx_dbl_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory.SeqCx
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V W : Type), (∀ x, hbd V W (hbd V W x) = 0) ∧ (∀ x, vbd V W (vbd V W x) = 0) ∧ (∀ x, hbd V W (vbd V W x) = vbd V W (hbd V W x)) := by
  first
  | exact @GlobalTheory.SeqCx.dbl_bd
  | exact @GlobalTheory.SeqCx.DblBd.hbd_vbd
  | exact @GlobalTheory.SeqCx.DblBd.vbd_vbd
  | exact @GlobalTheory.SeqCx.DblBd.hbd_hbd
  | exact @GlobalTheory.SeqCx.DblBd.vbd_mapDomain
  | exact @GlobalTheory.SeqCx.DblBd.hbd_mapDomain
  | exact @GlobalTheory.SeqCx.DblBd.vbd_single
  | exact @GlobalTheory.SeqCx.DblBd.hbd_single
  | exact @GlobalTheory.SeqCx.DblBd.single_eq_smul
end _root_.GlobalTheory.T
