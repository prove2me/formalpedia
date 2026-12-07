-- Prove2me | solution 1 for GlobalTheory.TowerRestrict.sympl_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:58:27.781381+00:00
-- url     : https://prove2.me/submissions/dccb7575-9e45-4b55-97c6-b0909d8857e8

import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionsSquareIntegrableHeisenbergUnitary
import Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormIsotropicPartAddMiddlePartStatement
import Definitions.hex_29.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionIsotropicSplitSmoothRealPointsStatement
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionIsotropicRestrictionNeZeroStatement
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Theorems.hex_93.hex_b0.Thm_GlobalTheory_FinTranslate_symplOH_zero_right
import Theorems.hex_c1.hex_9f.Thm_GlobalTheory_MixModel_symplOH_zero_right
import Theorems.hex_04.hex_32.Thm_GlobalTheory_T_symplecticForm_isotropicPart_add_middlePart
import Theorems.hex_72.hex_e6.Thm_GlobalTheory_ThetaSquare_symplOH_zero_right
import Theorems.hex_67.hex_9a.Thm_GlobalTheory_WeilVacMove_symplOH_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TowerRestrict
variable {D : D7}
variable {V V' W : HSp D} {r : ℕ} {C : Matrix (Fin V.rank) (Fin r) D.host.E}
  {B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.TowerRestrict
theorem _root_.solution (hs : IsIsoSplit V V' C B) (y y₀ : Mx D W.rank r) (x : WO V' W) :
    symplOH V W (isoPart V W C y + midPart V V' W B x) (isoPart V W C y₀) = 0 := by
  have := GlobalTheory.T.symplecticForm_isotropicPart_add_middlePart D V V' W r C B hs y y₀ x 0
  rwa [midPart_zero, add_zero, GlobalTheory.ThetaSquare.symplOH_zero_right] at this
end GlobalTheory.TowerRestrict
