-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.thb_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:54:06.248839+00:00
-- url     : https://prove2.me/submissions/56e29756-57f3-4316-b73d-79a27834f6ac

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_e5.hex_de.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_S_ext
import Theorems.hex_15.hex_e4.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_wirt_alt
import Theorems.hex_f7.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_wirt_zb
import Theorems.hex_dd.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_th
import Theorems.hex_6b.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_thb
import Theorems.hex_8e.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_fd_conj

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution (f : S τ) : thb (cj f) = cj (th f) := S_ext fun q => by
  rw [ev_cj, ev_th, ev_thb, wirt_alt, wirt_zb, fd_conj, fd_conj]
  simp only [map_mul, map_sub, Complex.conj_conj, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring
end Formalism.FourierDecayAlt.P.MAx2.J0
