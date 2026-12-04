-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.quantum_minor_point_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:46:42.685611+00:00
-- url     : https://prove2.me/submissions/d9bef279-c9f7-4dd2-b0e3-67c1da933ca9

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Theorems.hex_97.hex_3a.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_evaluation_bordered_minor_first
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_97.hex_0f.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_evalPt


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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
variable (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → E}
  (hJ : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J) (hr : RightEq k r z' l.castSucc D J)
include hz hz' hl hr
namespace Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
theorem _root_.solution {m : ℕ} (f b : Fin m → Fin (mdim k r l.succ)) (u : ℂ) {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r}
    (hg : g ∈ Glev k r l.succ) (hgD : g ∈ Dc1 l D c) :
    qminorOp (EH k r) (posL k r l.castSucc ∘ bE (e0 k l) (v0 k l ∘ f)) (posL k r l.castSucc ∘ bE (e0 k l) (v0 k l ∘ b))
        u J (w1 k r l (c l) * g) =
      evP (ho1 l hD.1) (rho E R.w l hD.1 (J0 hD.1 hJ)) c g (borderedMinorImage E l hD.1 z z' f b u) := stp_evalPt R.w hD.1 hJ (evaluation_bordered_minor_first R hz hz' hD hJ hl hr f b u) hc hg hgD
end Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
