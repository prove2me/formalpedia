-- Prove2me | solution 1 for HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues.exp_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:49.152518+00:00
-- url     : https://prove2.me/submissions/9ac2519a-4aa0-40a1-b392-dea1a26c12b2

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ef.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKIntMem
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_ca.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterFiniteOrderValuesInField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterValueBounds
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
open HeckeCharacterValueBounds.GlobalTheory HeckeCharacterValueBounds.GlobalTheory.CompanionTheory HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues
open Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E]
namespace HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues
theorem _root_.solution (m : ℕ) : (WithZero.exp (-((m : ℤ) + 1)) : WithZero (Multiplicative ℤ)) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega
end HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues
