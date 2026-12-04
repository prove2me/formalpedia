-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmoothRep.isTest_dTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:04:10.067513+00:00
-- url     : https://prove2.me/submissions/ba0132e7-8319-4ce7-ae53-ab883a621373

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionDerivativeIsTest
import Theorems.hex_0a.hex_38.Thm_GlobalTheory_CompanionTheory_SmoothRep_contDiff_mulRight
import Theorems.hex_24.hex_e6.Thm_GlobalTheory_CompanionTheory_SmoothRep_tsupport_dTest_subset
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.SmoothRep
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothRep
namespace GlobalTheory.CompanionTheory.SmoothRep
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (β : Lie E a → ℂ)
    (hβ : IsTest β) (X : Lie E a) : IsTest (dTest X β) := by
  have hfd := (contDiff_infty_iff_fderiv.mp hβ.contDiff).2
  refine IsTest.mk ?_ ?_ ?_
  · exact hfd.clm_apply (contDiff_mulRight X)
  · exact hβ.compact.mono' ((subset_tsupport _).trans (tsupport_dTest_subset X β))
  · exact (tsupport_dTest_subset X β).trans hβ.support
end GlobalTheory.CompanionTheory.SmoothRep
