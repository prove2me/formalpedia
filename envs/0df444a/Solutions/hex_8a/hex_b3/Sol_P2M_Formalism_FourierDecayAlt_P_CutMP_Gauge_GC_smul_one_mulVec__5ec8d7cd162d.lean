-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_smul_one_mulVec__5ec8d7cd162d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:22.628347+00:00
-- url     : https://prove2.me/submissions/6a4c4c88-0ae1-4eca-8d2a-04c97d929573

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_69.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.GTRRSecH
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution {k : ℕ} (c : ℂ) (u : Fin (k + 1) → ℂ) :
    (c • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) *ᵥ u = c • u := by
  rw [smul_mulVec, one_mulVec]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
