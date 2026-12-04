-- Prove2me | solution 2 for GlobalTheory.LiftDatComb.bar_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:38.189572+00:00
-- url     : https://prove2.me/submissions/54f04fe3-1759-4f99-8d83-eff02b8c1da9

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_72.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelDatumConjugatePlacesLevelEqCharacters
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_LevelPairing_bar_bar
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar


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
open GlobalTheory GlobalTheory.LiftDatComb
open GlobalTheory.LiftLevel GlobalTheory.LiftDat
variable {D : D7}
namespace GlobalTheory.LiftDatComb
theorem _root_.solution : Function.Surjective (GlobalTheory.SW.Lev.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) :=
  fun a => ⟨GlobalTheory.SW.Lev.bar a, GlobalTheory.SW.Lev.bar_bar a⟩
end GlobalTheory.LiftDatComb
