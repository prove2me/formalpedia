-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.adjoint_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:51:02.287154+00:00
-- url     : https://prove2.me/submissions/464c4dd0-3c45-4abb-bf10-77a4968e9f79

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_d9.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_sum_left_alt
import Theorems.hex_be.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_sum_right_alt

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Adj MeasureTheory
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AdjMatrix := by
  intro P a ha f g hf hg
  unfold ipA actA
  calc ∑ π, ip0 (∑ π', (a π π').1 (f π')) (g π)
      = ∑ π, ∑ π', ip0 ((a π π').1 (f π')) (g π) :=
        Finset.sum_congr rfl fun π _ => inner_sum_left_alt _ _ (fun π' _ => (ha π π').1 _ (hf π')) _
    _ = ∑ π, ∑ π', ip0 (f π') ((a π π').2.unop (g π)) :=
        Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun π' _ => (ha π π').2.2 _ (hf π') _ (hg π)
    _ = ∑ π', ∑ π, ip0 (f π') ((a π π').2.unop (g π)) := Finset.sum_comm
    _ = ∑ π', ip0 (f π') (∑ π, ((star a) π' π).1 (g π)) := by
        refine Finset.sum_congr rfl fun π' _ => ?_
        exact (inner_sum_right_alt (hf π') Finset.univ (fun π => ((star a) π' π).1 (g π))).symm
end Formalism.FourierDecayAlt.P
