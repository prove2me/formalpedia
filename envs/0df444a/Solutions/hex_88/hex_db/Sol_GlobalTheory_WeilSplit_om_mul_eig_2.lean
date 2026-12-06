-- Prove2me | solution 2 for GlobalTheory.WeilSplit.om_mul_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:59.038376+00:00
-- url     : https://prove2.me/submissions/e37c6679-e4ca-4153-9a06-6bd2720f0771

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {R : Type} [CommRing R]
namespace GlobalTheory.WeilSplit
theorem _root_.solution {G M : Type} [Monoid G] [AddCommGroup M] [Module ℂ M] (om : G →* Module.End ℂ M) {p p₁ p₂ : G}
    {c c₁ c₂ : Circle} {f : M} (hp : p = p₁ * p₂) (h₁ : om p₁ f = (c₁ : ℂ) • f) (h₂ : om p₂ f = (c₂ : ℂ) • f)
    (hc : c = c₂ * c₁) : om p f = (c : ℂ) • f := by
  rw [hp, hc, map_mul, Module.End.mul_apply, h₂, map_smul, h₁, smul_smul, Circle.coe_mul]
end GlobalTheory.WeilSplit
