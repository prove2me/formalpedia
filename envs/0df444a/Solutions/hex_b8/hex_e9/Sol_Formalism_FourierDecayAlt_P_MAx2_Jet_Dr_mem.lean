-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.Dr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:49:45.806679+00:00
-- url     : https://prove2.me/submissions/c5c5b2b1-48b4-46fa-a232-6adc289b8f58

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_dc.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_lev_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable (P : M.Par)
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
theorem _root_.solution : L.Dr ∈ TS P ∧ L.Drb ∈ TS P ∧ L.Dri ∈ TS P ∧ L.Drbi ∈ TS P := by
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, -⟩ := lev_mem P hL
  refine ⟨Subalgebra.list_prod_mem _ fun x hx => ?_, Subalgebra.list_prod_mem _ fun x hx => ?_,
    Subalgebra.list_prod_mem _ fun x hx => ?_, Subalgebra.list_prod_mem _ fun x hx => ?_⟩ <;>
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
    first | exact hc l | exact hcb l | exact hci l | exact hcbi l
end Formalism.FourierDecayAlt.P.MAx2.Jet
