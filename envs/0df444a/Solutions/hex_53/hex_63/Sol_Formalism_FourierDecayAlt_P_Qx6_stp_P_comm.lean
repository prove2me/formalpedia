-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_P_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:08:32.520458+00:00
-- url     : https://prove2.me/submissions/0413ea57-f5d2-42ef-9e14-3566c95fd796

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_cf.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_P_mulB_of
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "ho" => ho1 l hD
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "Ci" => mulB E l.succ (ho1 l hD) (aCi k l)
local notation "Cbi" => mulB E l.succ (ho1 l hD) (aCbi k l)
local notation "uu" => uC k r l.castSucc Y
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {a : Fn k r ℂ} (ha : SmoothFam k r l.succ (UU (Dc1 l D)) a)
    (h : ∀ c ∈ OmX r, ∀ g, pOp l (fun c' => a c' g) c = 0) (u : ℂ) :
    Commute (mulB E l.succ ho a) (bTee E l hD u) := by
  have := P_mulB_of (E := E) ho l ha 0 (fun c hc g => by rw [h c hc g, zero_mul])
  rw [zero_smul, add_zero] at this
  exact ((Commute.one_right _).smul_right u).add_right this.symm
end Formalism.FourierDecayAlt.P.Qx6
