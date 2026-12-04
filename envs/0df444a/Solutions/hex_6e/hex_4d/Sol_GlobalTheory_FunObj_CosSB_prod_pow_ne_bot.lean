-- Prove2me | solution 1 for GlobalTheory.FunObj.CosSB.prod_pow_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:28:54.131345+00:00
-- url     : https://prove2.me/submissions/d9547f69-88af-4e1b-8f91-230dcdabfca2

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.CosSB
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV GlobalTheory.LatVac
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.FunObj.CosSB
theorem _root_.solution {D : D7} (P : Finset (Pl D.host.E)) (n : ℕ) : (∏ w ∈ P, w.asIdeal ^ n) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
end GlobalTheory.FunObj.CosSB
