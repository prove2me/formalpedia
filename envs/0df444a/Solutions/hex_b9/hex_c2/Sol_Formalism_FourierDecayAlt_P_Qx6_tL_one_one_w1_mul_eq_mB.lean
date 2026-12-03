-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.tL_one_one_w1_mul_eq_mB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:10:56.409175+00:00
-- url     : https://prove2.me/submissions/329590ec-a45c-47c1-bde7-a7f84cc03792

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_f0.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aC
import Theorems.hex_bc.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCb
import Theorems.hex_a8.hex_d3.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_toJ
import Theorems.hex_e1.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_restricted_function_mem_left_space
import Theorems.hex_63.hex_4a.Thm_Formalism_FourierDecayAlt_P_Qx6_int_C
import Theorems.hex_62.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx6_tL_cell
import Theorems.hex_2d.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_ev_mul
import Theorems.hex_97.hex_0f.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_evalPt
import Theorems.hex_a8.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_q_ees
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)} (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D)
  {J : Mx k r → E} (hs : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J)
  (hr : RightEq k r z' l.castSucc D J) (Y : ℂ) {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r}
  (hg : g ∈ Glev k r l.succ) (hgD : g ∈ Dc1 l D c)
local notation "mm" => mulB E l.succ (ho1 l (And.left hD))
local notation "uu" => uC k r l.castSucc Y
local notation "ev" => evP (ho1 l (And.left hD)) (rho E (Rules.w R) l (And.left hD) (J0 (And.left hD) hs)) c g
include hl hc hg hgD
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution : tL k r z z' l.castSucc Y 1 1 J (w1 k r l (c l) * g) =
    ev (mm (aC k l) * (mm (aCb k l) * mB E l.succ (ho1 l hD.1) id id (uu - 1))) := by
  have h1 := (int_C R.w R.ep R.q hD (uu - 1)).toJ (restricted_function_mem_left_space hD hs hl)
  rw [← stp_q_ees] at h1
  rw [(tL_cell z z' l Y J (hc l) hg).2.2, stp_evalPt R.w hD.1 hs h1 hc hg hgD,
    stp_ev_mul _ (sf_aC l) _ hc hg hgD, stp_ev_mul _ (sf_aCb l) _ hc hg hgD, smul_smul]
  rfl
end Formalism.FourierDecayAlt.P.Qx6
