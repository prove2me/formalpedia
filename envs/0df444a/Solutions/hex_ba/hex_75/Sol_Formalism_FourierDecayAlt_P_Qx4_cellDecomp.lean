-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx4.cellDecomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T21:47:01.814066+00:00
-- url     : https://prove2.me/submissions/2e2496af-a039-44d5-8e89-6df92b97a6cb

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_35.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Theorems.hex_97.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx4_up_nlev
import Theorems.hex_5e.hex_ca.Thm_Formalism_FourierDecayAlt_P_Qx4_dec_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
local notation "⟪" u ", " v "⟫" => herm (Hpk k r) u v
variable {l : Fin r}
local notation "𝐞" => bvec (eI k r l)
local notation "𝐬" => bvec (esI k r l)
namespace Formalism.FourierDecayAlt.P.Qx4
theorem _root_.solution : CellDecomp := by
  intro k r l g hg
  obtain ⟨u, g₁, u', h⟩ := dec_exists hg.1 hg.2
  exact ⟨u, up_nlev h.hu, u', up_nlev h.hu', g₁, h.hg, h.eq⟩
end Formalism.FourierDecayAlt.P.Qx4
