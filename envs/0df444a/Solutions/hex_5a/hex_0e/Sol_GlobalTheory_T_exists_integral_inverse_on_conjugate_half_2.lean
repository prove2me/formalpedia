-- Prove2me | solution 2 for GlobalTheory.T.exists_integral_inverse_on_conjugate_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:11.282742+00:00
-- url     : https://prove2.me/submissions/77192c6c-264e-409f-8fee-909658796795

import Mathlib
import Definitions.hex_88.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseOnConjugateHalf
import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_02.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseOnConjugateHalfStatement
import Theorems.hex_82.hex_a2.Thm_GlobalTheory_HalfUnit_exists_int_inv_half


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
open GlobalTheory.LiftLevel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D), IsIdemSum e P → ∀ s : 𝓞 D.host.E, (∀ PP ∈ P, s ∉ conjI PP.asIdeal) → ∃ t : AE D, finPart D t ∈ intAE D ∧ t * incA D (s : D.host.E) * cA D e = cA D e := by
  first | exact @GlobalTheory.HalfUnit.exists_int_inv_half | exact GlobalTheory.HalfUnit.exists_int_inv_half | (intros; apply GlobalTheory.HalfUnit.exists_int_inv_half <;> assumption)
end _root_.GlobalTheory.T
