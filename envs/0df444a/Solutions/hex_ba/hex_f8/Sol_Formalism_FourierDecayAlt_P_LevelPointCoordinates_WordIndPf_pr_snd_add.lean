-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.pr_snd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:50:53.68696+00:00
-- url     : https://prove2.me/submissions/f46a95b7-5a31-4f23-a427-4faf5aecacdd

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Type} [Fintype S] [DecidableEq S]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
theorem _root_.solution (x y : Q.Pr V) : (x + y).2.unop = x.2.unop + y.2.unop := rfl
end Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
