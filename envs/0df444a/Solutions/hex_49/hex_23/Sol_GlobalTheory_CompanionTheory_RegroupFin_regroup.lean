-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RegroupFin.regroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:51:44.876585+00:00
-- url     : https://prove2.me/submissions/99d66d0f-7fbd-40ba-93fc-0f4dfba9e70c

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_3e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteConjugacyExists
import Definitions.hex_ce.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G8FiniteAuxiliaryStatement
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_CompanionTheory_RegroupFin_regroup_of_cjEx
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_CjEx_cjEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RegroupFin
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.RegroupFin
theorem _root_.solution : Regroup := regroup_of_cjEx GlobalTheory.CompanionTheory.CjEx.cjEx
end GlobalTheory.CompanionTheory.RegroupFin
