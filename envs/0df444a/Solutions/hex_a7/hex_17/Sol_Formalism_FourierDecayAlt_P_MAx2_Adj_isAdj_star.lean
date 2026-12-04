-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.isAdj_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:52:57.892011+00:00
-- url     : https://prove2.me/submissions/56df25eb-36d0-4d82-a47d-af71fcea9f47

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_a6.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_conj_symm_alt
import Theorems.hex_0a.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_star_fst
import Theorems.hex_0d.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_star_snd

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Adj
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.Adj
theorem _root_.solution {a : (anQ r TT).Pr} (ha : IsAdj a) : IsAdj (star a) :=
  ⟨fun f hf => by rw [star_fst]; exact ha.2.1 f hf,
    fun g hg => by rw [star_snd]; exact ha.1 g hg,
    fun f hf g hg =>
      calc ip0 ((star a).1 f) g = ip0 (a.2.unop f) g := rfl
        _ = conj (ip0 g (a.2.unop f)) := inner_conj_symm_alt _ _
        _ = conj (ip0 (a.1 g) f) := congrArg conj (ha.2.2 g hg f hf).symm
        _ = ip0 f (a.1 g) := (inner_conj_symm_alt _ _).symm
        _ = ip0 f ((star a).2.unop g) := rfl⟩
end Formalism.FourierDecayAlt.P.MAx2.Adj
