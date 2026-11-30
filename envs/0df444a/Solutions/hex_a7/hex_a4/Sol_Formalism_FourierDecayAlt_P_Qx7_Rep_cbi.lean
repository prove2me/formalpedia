-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.Rep.cbi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:48:33.479106+00:00
-- url     : https://prove2.me/submissions/6de2df19-22db-469f-8bef-7dd2204edeb2

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_df.hex_c5.Thm_P2M_Formalism_FourierDecayAlt_P_Qx7_ev_shS__5785fb974476

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (β : ℂ) (n : ℤ) (l : Fin r)
variable {β n l}
namespace Formalism.FourierDecayAlt.P.Qx7
namespace Rep
theorem _root_.solution {G : Set (Mx k r)} {Φ : Fn k r E} {L : List (Term k r E)} (h : Rep β n l G Φ L) :
    Rep β n l G (crd (cbiOp l) Φ) (shS' L) := by
  intro c hc g hg
  show (star (c l))⁻¹ • Φ c g = _
  rw [h c hc g hg, ev_shS']
end Rep
end Formalism.FourierDecayAlt.P.Qx7
