-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.aY_comm_bTee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:03.210632+00:00
-- url     : https://prove2.me/submissions/69e0d68c-03c7-408b-b359-6fbddc0f7dcb

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_cf.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_P_mulB_of
import Theorems.hex_03.hex_c8.Thm_Formalism_FourierDecayAlt_P_Qx6_pOp_const
import Theorems.hex_de.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aY


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
namespace Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
theorem _root_.solution (t : Fin (mdim k r l.succ)) (u : ℂ) :
    mulB E l.succ (ho1 l hD) (aY z l.succ t) * bTee E l hD u = bTee E l hD u * mulB E l.succ (ho1 l hD) (aY z l.succ t) := by
  have h := P_mulB_of (E := E) (ho1 l hD) l (sf_aY z t) 0 (fun c _ g => by
    rw [zero_mul]; exact pOp_const l _ c)
  rw [zero_smul, add_zero] at h
  unfold bTee
  rw [mul_add, add_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
end Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
