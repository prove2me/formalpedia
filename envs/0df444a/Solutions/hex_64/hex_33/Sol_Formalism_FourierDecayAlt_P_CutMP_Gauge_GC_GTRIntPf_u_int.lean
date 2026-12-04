-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf.u_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:34:01.071485+00:00
-- url     : https://prove2.me/submissions/05753440-7ce1-478b-a3f7-52148b05bd38

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_2f.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NotCdomRaiseOfLt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommonEigenvectors
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_f7.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
theorem _root_.solution (P : M.Par) (hOK : P.OK) (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ P.k) : ∃ n : ℤ, P.u i - P.u 1 = n :=
  hOK.int_u i (Finset.mem_Icc.2 ⟨hi, hik⟩)
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
