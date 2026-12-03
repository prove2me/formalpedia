-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_evalPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:50:24.361222+00:00
-- url     : https://prove2.me/submissions/ccacf7a4-69bc-4237-acb4-fbc29d10d23c

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_25.hex_f7.Thm_Formalism_FourierDecayAlt_P_Qx6_good_qm
import Theorems.hex_da.hex_19.Thm_Formalism_FourierDecayAlt_P_Qx6_quantum_minor_level_eq_hat
import Theorems.hex_d5.hex_95.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_apply
import Theorems.hex_f6.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_pt_mem
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_f0.hex_e4.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_toV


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
  {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hW : WeylLevelElementFacts) (hD : IsOpen D) {J : Mx k r → E} (hJ : SmoothLev k r l.castSucc D J)
    {VL : Submodule ℂ (levData E l.castSucc hD).V} {t : ℕ} {a b : Fin t → Fin (mdim k r l.castSucc)} {u : ℂ}
    {T' : Module.End ℂ (sfData E l.succ (ho1 l hD)).V}
    (h : IntJ (rho E hW l hD) VL (J0 hD hJ) (qminor (E0 E l.castSucc hD) a b u) T')
    {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r l.succ) (hgD : g ∈ Dc1 l D c) :
    qminorOp (EH k r) (posL k r l.castSucc ∘ a) (posL k r l.castSucc ∘ b) u J (w1 k r l (c l) * g) =
      evP (ho1 l hD) (rho E hW l hD (J0 hD hJ)) c g T' := by
  show _ = ((T' (rho E hW l hD (J0 hD hJ)) : (sfData E l.succ (ho1 l hD)).V) : Fn k r E) c g
  rw [← h.2, rho_apply hW l hD _ hc hg hgD, quantum_minor_level_eq_hat]
  unfold J0
  rw [HatData.hat_toV (good_qm hD a b u) hJ]
  exact (level_restriction_apply_on _ (pt_mem hW l hc hg hgD)).symm
end Formalism.FourierDecayAlt.P.Qx6
