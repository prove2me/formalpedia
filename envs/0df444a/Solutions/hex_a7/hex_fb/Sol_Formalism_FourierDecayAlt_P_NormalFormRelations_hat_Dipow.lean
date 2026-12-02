-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.hat_Dipow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:04:11.720716+00:00
-- url     : https://prove2.me/submissions/dd41e431-5774-4490-9203-31e3616b8ceb

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_62.hex_8c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDi
import Theorems.hex_c3.hex_22.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_one
import Theorems.hex_55.hex_37.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_pass
import Theorems.hex_bb.hex_62.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_NFHypA_cl
import Theorems.hex_51.hex_54.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_hat_Di
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A} (H : NFHypA L st B K)
include H
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (n : ℕ) : ∀ X ∈ hats L, X * L.Di ^ n ∈ NFs L B (L.Di ^ n) 1 := by
  induction n with
  | zero => intro X hX; simpa using nfs_one (P := 1) B.one_mem hX
  | succ n ih =>
    intro X hX
    rw [pow_succ, ← mul_assoc]
    exact nfs_pass (fun b hb => (H.cl hb (cDi L)).pow_right n) (hat_Di H) (ih X hX)
end Formalism.FourierDecayAlt.P.NormalFormRelations
