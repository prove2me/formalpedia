-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.quantum_jacobi_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:50:29.010525+00:00
-- url     : https://prove2.me/submissions/2cf2dac4-6322-4f31-a767-6e4e57b4aae2

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Theorems.hex_2f.hex_b1.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_jac2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.QJacobi := by
  intro A _ _ t E hE u i q j p
  by_cases hiq : i = q
  · subst hiq
    simp
  rcases t with _ | _ | m
  · exact i.elim0
  · exact absurd (Fin.ext (by omega)) hiq
  · exact Formalism.FourierDecayAlt.P.QuantumMinorExpansion.jac2 E hE u i q j p hiq
end Formalism.FourierDecayAlt.P
