-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.signed_sum_mulB_mB_eq_neg_tt_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:13:54.510675+00:00
-- url     : https://prove2.me/submissions/b5c1acc7-1ed2-4491-b5e7-bfb75c079b04

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_a7.hex_8d.Thm_Formalism_FourierDecayAlt_P_Qx6_signed_first_column_expansion_block01
import Theorems.hex_f8.hex_80.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_sumA
import Theorems.hex_be.hex_54.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_uC_succ2
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "ho" => ho1 l hD
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "Ci" => mulB E l.succ (ho1 l hD) (aCi k l)
local notation "Cbi" => mulB E l.succ (ho1 l hD) (aCbi k l)
local notation "uu" => uC k r l.castSucc Y
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (A X : Module.End ℂ (sfData E l.succ ho).V) :
    (∑ w : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ), ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
      (A * mulB E l.succ ho (aYb z l.succ w) * mB E l.succ ho (skip1 w) (skip1 x) (uu - 2) * X *
        (xv k r z' l.succ x • 1))) = -(A * tt 0 1 * X) := by
  rw [stp_sumA A X (fun w x => ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ)) (fun _ x => xv k r z' l.succ x)
    (fun w _ => mulB E l.succ ho (aYb z l.succ w)) (fun w x => mB E l.succ ho (skip1 w) (skip1 x) (uu - 2)),
    stp_uC_succ2, signed_first_column_expansion_block01, mul_neg, neg_mul]
end Formalism.FourierDecayAlt.P.Qx6
