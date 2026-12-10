-- Prove2me | solution 1 for GlobalTheory.SeesawSmall.attChr_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:33.330398+00:00
-- url     : https://prove2.me/submissions/dd9bce7d-8dcb-4ae4-9ce6-f8adb04510b3

import Mathlib
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPair
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroAtZero
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct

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
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.RouteSeesaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeesawSmall
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.MixModel
variable {D : D7}
variable {C : Type*} [CommGroup C]
namespace GlobalTheory.SeesawSmall
theorem _root_.solution (μ χ η : C) {a b : ℕ} (hab : Odd a ↔ Odd b) (k : ℕ) :
    Formalism.IndefR.Lift.attChr μ η a * (Formalism.IndefR.Lift.attChr χ η b)⁻¹ = μ * η ^ k / (χ * η ^ k) := by
  unfold Formalism.IndefR.Lift.attChr
  rw [mul_div_mul_right_eq_div]
  by_cases h : Odd a
  · rw [if_pos h, if_pos (hab.1 h), _root_.mul_inv_rev, inv_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc η⁻¹, inv_mul_cancel,
      one_mul]
  · rw [if_neg h, if_neg (fun h' => h (hab.2 h')), div_eq_mul_inv]
end GlobalTheory.SeesawSmall
