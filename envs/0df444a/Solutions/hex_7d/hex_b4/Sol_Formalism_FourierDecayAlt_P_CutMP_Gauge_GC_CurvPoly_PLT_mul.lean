-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.PLT.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:43:08.181186+00:00
-- url     : https://prove2.me/submissions/0cea5e0d-2950-4864-ad36-9dbf59d62756

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
import Theorems.hex_e1.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_polyIn_mul
import Theorems.hex_02.hex_31.Thm_UpperTheory_Reformulated_B_Qk18_polyIn_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
noncomputable section
variable {R : Type} [Ring R] [Algebra ℂ R]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
namespace PLT
theorem _root_.solution {a b : ℕ} {f g : ℂ → R} (hf : PLT (a + 1) f) (hg : PLT (b + 1) g) :
    PLT (a + b + 1) (fun s => f s * g s) :=
  Formalism.FourierDecayAlt.P.MAx3.PG.polyIn_mul (f := f) (g := g) hf hg
end PLT
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
