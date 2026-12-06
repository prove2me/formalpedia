-- Prove2me | solution 2 for GlobalTheory.T.exists_conjugatePlace_cmField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:57.494762+00:00
-- url     : https://prove2.me/submissions/583d2ad4-4f6d-4aae-8f77-7ced33d3245d

import Mathlib
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjugatePlaceCmField
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_c8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjugatePlaceCmFieldStatement
import Theorems.hex_99.hex_59.Thm_GlobalTheory_ConjPlace_exists_conj_place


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
theorem _root_.solution : ∀ (D : D7) (PP : Formalism.L2.DIV.Pl D.host.E), ∃ PP' : Formalism.L2.DIV.Pl D.host.E, PP'.asIdeal = conjI PP.asIdeal ∧ Formalism.IndefR.Lev.IsConjPl PP' PP := by
  first | exact @GlobalTheory.ConjPlace.exists_conj_place | exact GlobalTheory.ConjPlace.exists_conj_place | (intros; apply GlobalTheory.ConjPlace.exists_conj_place <;> assumption)
end _root_.GlobalTheory.T
