-- Prove2me | solution 1 for GlobalTheory.T.subquotient_of_non_nilpotent_variant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:11:21.180107+00:00
-- url     : https://prove2.me/submissions/45cb7674-34a7-4f65-b3da-ea24e2955401

import Mathlib
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariant
import Definitions.hex_9b.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfEig
import Definitions.hex_f4.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfNonNilpotentVariantStatement
import Theorems.hex_3c.hex_fc.Thm_GlobalTheory_CompanionTheory_HeckeSub_subOfNonNil_of_subquot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ι : Type) [Fintype ι] [DecidableEq ι], SubOfNonNil' F ι := by
  first | exact @GlobalTheory.CompanionTheory.HeckeSub.subOfNonNil_of_subquot | exact GlobalTheory.CompanionTheory.HeckeSub.subOfNonNil_of_subquot | (intros; apply GlobalTheory.CompanionTheory.HeckeSub.subOfNonNil_of_subquot <;> assumption)
end _root_.GlobalTheory.T
