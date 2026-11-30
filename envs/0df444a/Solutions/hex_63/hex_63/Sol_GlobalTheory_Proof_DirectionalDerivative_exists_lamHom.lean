-- Prove2me | solution 1 for GlobalTheory.Proof.DirectionalDerivative.exists_lamHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:19:46.407667+00:00
-- url     : https://prove2.me/submissions/0164ac86-b4ba-451c-a5e3-a03f84f33e9f

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ}
namespace GlobalTheory.Proof.DirectionalDerivative
theorem _root_.solution {A : Type} [Field A] [NumberField A] (f : A →+* ℂ) :
    ∃ g : A →+* ℂ_[p], ∀ x, lamC lam (f x) = g x := by
  have hm : ∀ x, f x ∈ Qbar := fun x =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom f.toRatAlgHom)
  exact ⟨lam.comp (f.codRestrict Qbar hm), fun x => dif_pos (hm x)⟩
end GlobalTheory.Proof.DirectionalDerivative
