-- Prove2me | solution 1 for GlobalTheory.SphJet.UnitaryFlow.hasDerivAt_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:26.352895+00:00
-- url     : https://prove2.me/submissions/6652343e-6e82-44ec-9de0-ad2e08dea1e1

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFlowCoeffEqOfTaylorSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.UnitaryFlow
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SphJet.UnitaryFlow
theorem _root_.solution (U : ℝ → (H →L[ℂ] H)) (hadd : ∀ s t, U (s + t) = U s * U t)
    (a b : H) (h : HasDerivAt (fun t => U t a) b 0) (s : ℝ) :
    HasDerivAt (fun t => U t a) (U s b) s := by
  have h1 : HasDerivAt (fun t => U (t - s) a) b s := by
    have h' : HasDerivAt (fun t => U t a) b (s - s) := by rw [sub_self]; exact h
    exact h'.comp_sub_const s s
  have h2 : HasDerivAt (fun t => U s (U (t - s) a)) (U s b) s :=
    ((U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
  have h3 : (fun t => U s (U (t - s) a)) = fun t => U t a := by
    funext t
    have e := hadd s (t - s)
    rw [show s + (t - s) = t by ring] at e
    rw [e]
    rfl
  rwa [h3] at h2
end GlobalTheory.SphJet.UnitaryFlow
