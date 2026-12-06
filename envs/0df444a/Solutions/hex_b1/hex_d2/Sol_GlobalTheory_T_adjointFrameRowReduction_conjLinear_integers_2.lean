-- Prove2me | solution 2 for GlobalTheory.T.adjointFrameRowReduction_conjLinear_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:59:55.936095+00:00
-- url     : https://prove2.me/submissions/784b6327-3c85-40db-9f13-e3061c93c6f6

import Mathlib
import Definitions.hex_ff.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameRowReductionConjLinearIntegers
import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_ef.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameRowReductionConjLinearIntegersStatement
import Theorems.hex_f3.hex_a4.Thm_GlobalTheory_RowLin_rowRed_smul_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : HSp D) (βT : GL (Fin T.rank) (EAf D)) (a e : AE D) (PP : Formalism.L2.DIV.Pl D.host.E) (u v : Fin T.rank → D.host.E), IsIntM (GlobalTheory.LiftDat.rowAdj T βT a e u) → IsIntM (GlobalTheory.LiftDat.rowAdj T βT a e v) → ∀ c : 𝓞 D.host.E, IsIntM (GlobalTheory.LiftDat.rowAdj T βT a e ((c : D.host.E) • u + v)) ∧ GlobalTheory.LiftDat.rowRed T βT a e PP ((c : D.host.E) • u + v) = fun j => Ideal.Quotient.mk PP.asIdeal (GlobalTheory.SW.Lev.bar c) * GlobalTheory.LiftDat.rowRed T βT a e PP u j + GlobalTheory.LiftDat.rowRed T βT a e PP v j := by
  first | exact @GlobalTheory.RowLin.rowRed_smul_add | exact GlobalTheory.RowLin.rowRed_smul_add | (intros; apply GlobalTheory.RowLin.rowRed_smul_add <;> assumption)
end _root_.GlobalTheory.T
