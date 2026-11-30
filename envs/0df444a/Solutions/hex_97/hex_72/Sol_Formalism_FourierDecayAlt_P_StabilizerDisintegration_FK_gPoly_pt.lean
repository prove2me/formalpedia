-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.FK.gPoly_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:24.907031+00:00
-- url     : https://prove2.me/submissions/b28a9590-fb73-40f1-b2e6-80ee703a7f05

import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_f3.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreIntegralCells

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.FK
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.FK
theorem _root_.solution (TT : ℝ) (a : C.LPt) : PBI.gPoly TT (D.ptMatN a (r + 1)) = D.ptG TT r a := by
  have h : (D.ptMatN a (r + 1)).submatrix Fin.castSucc Fin.castSucc = D.ptMatN a r := by
    ext i j
    rfl
  unfold PBI.gPoly D.ptG
  rw [h]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.FK
