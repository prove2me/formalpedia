-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:07:40.263203+00:00
-- url     : https://prove2.me/submissions/e31228c2-280a-4ae7-a4d7-cd4d5f0e6598

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_62.hex_8c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDi
import Theorems.hex_02.hex_74.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_mul_gen
import Theorems.hex_55.hex_37.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_pass
import Theorems.hex_bb.hex_62.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_NFHypA_cl
import Theorems.hex_a7.hex_fb.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_hat_Dipow
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
theorem _root_.solution {n : ℕ} {x y : A} (hx : x ∈ NFs L B L.Di 1) (hy : y ∈ NFs L B (L.Di ^ n) n) :
    x * y ∈ NFs L B (L.Di ^ (n + 1)) (n + 1) := by
  rw [pow_succ']
  refine nfs_mul_gen (fun b hb => H.cl hb (cDi L)) (fun X hX b hb => ?_) hx hy
  rw [← mul_assoc]
  have := nfs_pass (P := 1) (fun b _ => Commute.one_right b) (hat_Dipow H n) (H.hat X hX b hb)
  rwa [one_mul] at this
end Formalism.FourierDecayAlt.P.NormalFormRelations
