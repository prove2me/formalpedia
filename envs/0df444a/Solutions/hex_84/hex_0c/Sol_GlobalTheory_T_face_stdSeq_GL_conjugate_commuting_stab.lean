-- Prove2me | solution 1 for GlobalTheory.T.face_stdSeq_GL_conjugate_commuting_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:31:49.759722+00:00
-- url     : https://prove2.me/submissions/d018bac3-5830-4402-ab5e-d67daf527c1d

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_a2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_FaceStdSeqGLConjugateCommutingStab
import Theorems.hex_74.hex_17.Thm_GlobalTheory_HomStab_FacePerm_pm_mulVec
import Theorems.hex_e4.hex_00.Thm_GlobalTheory_HomStab_FacePerm_vecMul_pm
import Theorems.hex_eb.hex_7a.Thm_GlobalTheory_HomStab_FacePerm_pm_mul_apply
import Theorems.hex_ae.hex_48.Thm_GlobalTheory_HomStab_FacePerm_mul_pm_apply
import Theorems.hex_9e.hex_0d.Thm_GlobalTheory_HomStab_FacePerm_cyc_val
import Theorems.hex_39.hex_86.Thm_GlobalTheory_HomStab_FacePerm_cycInv_val
import Theorems.hex_21.hex_8e.Thm_GlobalTheory_HomStab_FacePerm_cyc_cycInv
import Theorems.hex_e4.hex_36.Thm_GlobalTheory_HomStab_FacePerm_cycInv_cyc
import Theorems.hex_04.hex_7f.Thm_GlobalTheory_HomStab_FacePerm_pairAct_pmU
import Theorems.hex_09.hex_6f.Thm_GlobalTheory_HomStab_exists_perm_face_stdSeq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (n p : ℕ) (h : p + 1 ≤ n) (i : Fin (p + 1)), ∃ g : GL (Fin n) R, g • face R n p i (stdSeq R n (p + 1) h) = stdSeq R n p (by omega) ∧ ∀ x : GL (Fin (n - (p + 1))) R, g * stab R (n - (p + 1)) n (Nat.sub_le _ _) x = stab R (n - (p + 1)) n (Nat.sub_le _ _) x * g := by
  first
  | exact @GlobalTheory.HomStab.exists_perm_face_stdSeq
  | exact @GlobalTheory.HomStab.FacePerm.pairAct_pmU
  | exact @GlobalTheory.HomStab.FacePerm.cycInv_cyc
  | exact @GlobalTheory.HomStab.FacePerm.cyc_cycInv
  | exact @GlobalTheory.HomStab.FacePerm.cycInv_val
  | exact @GlobalTheory.HomStab.FacePerm.cyc_val
  | exact @GlobalTheory.HomStab.FacePerm.mul_pm_apply
  | exact @GlobalTheory.HomStab.FacePerm.pm_mul_apply
  | exact @GlobalTheory.HomStab.FacePerm.vecMul_pm
  | exact @GlobalTheory.HomStab.FacePerm.pm_mulVec
  | exact @GlobalTheory.HomStab.FacePerm.pm_id
  | exact @GlobalTheory.HomStab.FacePerm.pm_mul
end _root_.GlobalTheory.T
