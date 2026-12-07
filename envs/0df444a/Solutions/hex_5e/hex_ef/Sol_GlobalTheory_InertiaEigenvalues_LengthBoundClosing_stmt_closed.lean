-- Prove2me | solution 1 for GlobalTheory.InertiaEigenvalues.LengthBoundClosing.stmt_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:04:35.791592+00:00
-- url     : https://prove2.me/submissions/8e5023cb-38ef-48d0-932d-86c550e4cd02

import Definitions.hex_7b.hex_75.Def_Formalism_AdmissibleDesigns_RestrictedSevenEightOfFull
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_7a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundAtPointAllLocalisationsOfObjectConditionsAlStatement
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_da.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthBoundOfRowConditionsAndDualityTheorems
import Theorems.hex_48.hex_6e.Thm_Formalism_MainNotions_LargeLevelLemmas_second_statement
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_second_statement
import Theorems.hex_cf.hex_3e.Thm_GlobalTheory_T_integralityFromMetric_of_designConditionAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.LengthBoundClosing
namespace GlobalTheory.InertiaEigenvalues.LengthBoundClosing
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ D : D7, Formalism.MainNotions.N.K.Rows.AllDesignConditions D → TruncatedSeriesCountingIdentities.Stmt D := by
  intro hA hB hT hE D h51
  exact ⟨GlobalTheory.T.integralityFromMetric_of_designConditionAll hA hB hT hE D h51, Formalism.MainNotions.TruncatedSeriesCountingIdentities.second_statement D⟩
end GlobalTheory.InertiaEigenvalues.LengthBoundClosing
