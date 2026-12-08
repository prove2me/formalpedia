-- Prove2me | solution 2 for GlobalTheory.T.goodForms_spanned_by_thetaSeries_of_classSums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:41:53.246067+00:00
-- url     : https://prove2.me/submissions/1a9ecd59-f58d-415d-891d-97bae7657aad

import Mathlib
import Definitions.hex_62.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodFormsSpannedByThetaSeriesOfClassSums
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_a7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodFormsSpannedByThetaSeriesOfClassSumsStatement
import Theorems.hex_41.hex_90.Thm_GlobalTheory_TwInputs_spanGood_of_sumOnto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ρ : Setup D.ntw) (hρ : ρ.Good) (rd : Rds D.nexp ρ), ∀ i, SumOnto rd i → SpanGood rd i := by
  first | exact @GlobalTheory.TwInputs.spanGood_of_sumOnto | exact GlobalTheory.TwInputs.spanGood_of_sumOnto | (intros; apply GlobalTheory.TwInputs.spanGood_of_sumOnto <;> assumption)
end _root_.GlobalTheory.T
