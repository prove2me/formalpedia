-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_ER_rw_clm__297444517fee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:02:44.257275+00:00
-- url     : https://prove2.me/submissions/4b13125a-8dab-4f9e-ace3-f00cbf70a5fb

import Definitions.hex_0d.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjSCut
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
import Theorems.hex_53.hex_52.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_rdV_clm
import Theorems.hex_d0.hex_0e.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_rw_contDiff
import Theorems.hex_7c.hex_e0.Thm_Formalism_FourierDecayAlt_Q_TPresMain_rdV_clm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution (Λ : E →L[ℂ] E') {ψ : B.Mat k r → E} (hψ : ContDiff ℝ ∞ ψ) :
    ∀ w : List (B.Mat k r), B.Rw w (fun g => Λ (ψ g)) = fun g => Λ (B.Rw w ψ g)
  | [] => rfl
  | X :: w => by
    show RdV X (B.Rw w (fun g => Λ (ψ g))) = fun g => Λ (RdV X (B.Rw w ψ) g)
    rw [solution Λ hψ w, rdV_clm Λ (rw_contDiff hψ w) X]
end Formalism.FourierDecayAlt.P.CutMP.ER
