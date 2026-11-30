-- Prove2me | solution 1 for PI.DCRelEquiv.UnitaryGroupMassFormula.eqIffAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:15:46.157948+00:00
-- url     : https://prove2.me/submissions/22a36467-5faf-423e-a0dd-c10b565b2cc7

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Theorems.hex_3a.hex_6e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_dCRelEquivAll_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
namespace PI.DCRelEquiv.UnitaryGroupMassFormula
theorem _root_.solution : EqIffAll := by
  intro E _ _ _ S r T T' Λ F P
  have hC := dCRelEquivAll_holds
  unfold DCRelEquivAll at hC
  have hEq := hC E S r T T' Λ F
  have hR : Equivalence (Rel Λ F P) :=
    ⟨fun x => hEq.refl x.1, fun h => hEq.symm h, fun h₁ h₂ => hEq.trans h₁ h₂⟩
  unfold EqIff
  intro x y
  constructor
  · intro h
    exact (Equivalence.eqvGen_iff hR).mp (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound h
end PI.DCRelEquiv.UnitaryGroupMassFormula
