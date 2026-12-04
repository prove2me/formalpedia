-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.g_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:23:18.068384+00:00
-- url     : https://prove2.me/submissions/b71cd835-8985-450f-808c-0b531866d0f5

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_47.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_hat_mem
import Theorems.hex_22.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_io_mem
import Theorems.hex_25.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_frame_mem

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
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
theorem _root_.solution (l : ℕ) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (w : List ℝ) (Y : ℝ) :
    g1 P L w Y ∈ US P (Fin w.length) ∧ g2 P l L w Y ∈ US P (Fin w.length) := by
  obtain ⟨h1, h2⟩ := hat_mem P hL (Y : ℂ)
  refine ⟨io_mem P h1, add_mem (io_mem P h2) (mul_mem ((frame_mem P l hL (wordP w)).1 _) (io_mem P h1))⟩
end Formalism.FourierDecayAlt.P.MAx2.Jet
