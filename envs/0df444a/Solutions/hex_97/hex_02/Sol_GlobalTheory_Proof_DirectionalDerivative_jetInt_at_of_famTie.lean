-- Prove2me | solution 1 for GlobalTheory.Proof.DirectionalDerivative.jetInt_at_of_famTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:17:05.033543+00:00
-- url     : https://prove2.me/submissions/c1ca4db0-1c4e-4ad0-8301-c7ba13800b7d

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Theorems.hex_49.hex_b7.Thm_GlobalTheory_Proof_DirectionalDerivative_jetInt_at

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
namespace GlobalTheory.Proof.DirectionalDerivative
theorem _root_.solution (D : D7) (Dx : DivX D) (Tw : TwForms D) (E : KerEnt D Dx Tw)
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
    (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ))
    (h : FamTie D cc δ χ → B.IntP χ ∧ GL3Theta.kerComb D cc δ (B.eNat χ)) :
    JetInt_at D Dx Tw E cc δ B χ O :=
  fun hF => jetInt_at D Dx Tw E cc δ B χ O (h hF).1 (h hF).2 hF
end GlobalTheory.Proof.DirectionalDerivative
