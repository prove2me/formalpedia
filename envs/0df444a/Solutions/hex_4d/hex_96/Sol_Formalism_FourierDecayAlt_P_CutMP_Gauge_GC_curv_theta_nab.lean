-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curv_theta_nab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:07:26.640728+00:00
-- url     : https://prove2.me/submissions/2d9d38ff-bf55-44a4-bfd9-1edeedc4facc

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
import Definitions.hex_86.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvBlock
import Theorems.hex_40.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curv_theta_split
import Theorems.hex_ad.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curvature_theta_commutator_nabla
import Theorems.hex_91.hex_ef.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curv_K_nab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
open Formalism.FourierDecayAlt.P.NFx4.NO
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (hRel : d.Rel) : ThetaC d * d.L.nab = d.L.nab * ThetaC d - d.L.nab +
    d.L.ζb * (d.L.nabs * d.L.nab - d.L.nab * d.L.nabs) +
    algebraMap ℂ A (P.TT : ℂ) * d.L.ζb * d.L.GGi * d.L.GGi * d.κ (fun ρ => ((-2 * M.aC P ρ : ℝ) : ℂ)) := by
  rw [curv_theta_split, add_mul, curvature_theta_commutator_nabla, curv_K_nab d hRel, mul_add]; abel
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
