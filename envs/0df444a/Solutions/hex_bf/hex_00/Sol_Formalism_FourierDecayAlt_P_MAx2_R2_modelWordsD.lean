-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.modelWordsD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:24:39.609751+00:00
-- url     : https://prove2.me/submissions/17c8f0ec-488b-4b9b-a225-e262cd241d8d

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_2c.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_first_clause
import Theorems.hex_f4.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx1_sitesOKM
import Theorems.hex_00.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx1_sites_eq
import Theorems.hex_5b.hex_bb.Thm_Formalism_FourierDecayAlt_P_conjugate_word_eigen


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Matrix
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution : Formalism.FourierDecayAlt.MA.ModelWordsD := by
  intro P _ D hL l S _ _ w hw
  have : Fact (D.Laws P.TT) := ⟨hL⟩
  have hs : SitesOK (K := ℂ) (startM P D l).QQ (sites P D) := by
    rw [Formalism.FourierDecayAlt.P.MAx1.sites_eq]; exact Formalism.FourierDecayAlt.P.MAx1.sitesOKM P D l
  exact ⟨first_clause w hw _ _ hs, fun Y h1 h2 z => Formalism.FourierDecayAlt.P.conjugate_word_eigen ℂ _ S _ _ w Y hs hw h1 h2 z⟩
end Formalism.FourierDecayAlt.P.MAx2.R2
