-- Prove2me | solution 1 for GlobalTheory.T.parameters_ok_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:48:06.242485+00:00
-- url     : https://prove2.me/submissions/de0c8054-8940-42e5-8bb0-cac76d5c2205

import Mathlib
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ParametersOkOfLaws
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_bc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ParametersOkOfLawsStatement
import Theorems.hex_f9.hex_ce.Thm_GlobalTheory_FinalJoin2_liftIndexParameterConditions_of_coreAndShortLaws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (J : CoreJ D) (T : Top D) (EX : ErrX D) (p : ℕ), LawsJ J → LawsP T → LawsSh T → T.toCore = J.toCore → T.Q.Canon → FieldOK0 D p → HalfEX T.toCore EX → (∀ j, InR D j → ∀ n, (T.dδ j n).l₂.A = 1 ∧ (T.dδ j n).pd = p) → ∀ j, InR D j → ParOK T EX p j := by
  first | exact @GlobalTheory.FinalJoin2.liftIndexParameterConditions_of_coreAndShortLaws | exact GlobalTheory.FinalJoin2.liftIndexParameterConditions_of_coreAndShortLaws | (intros; apply GlobalTheory.FinalJoin2.liftIndexParameterConditions_of_coreAndShortLaws <;> assumption)
end _root_.GlobalTheory.T
