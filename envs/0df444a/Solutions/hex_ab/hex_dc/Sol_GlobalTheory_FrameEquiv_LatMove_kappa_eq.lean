-- Prove2me | solution 1 for GlobalTheory.FrameEquiv.LatMove.kappa_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:06.794525+00:00
-- url     : https://prove2.me/submissions/f6057f54-d981-408a-86a5-2ad9784987e8

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_7e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarkedLatticeIsometryDoubleCosetMove
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.LatMove
namespace GlobalTheory.FrameEquiv.LatMove
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X X' : Data E r) (τ : E →+* ℂ)
    (h : τ ∈ X.Ψ) (h' : τ ∈ X'.Ψ) (hξ : X.ξ0 = X'.ξ0) : X.κ0 = X'.κ0 := by
  have s1 : (τ X.κ0).im < 0 := X.κ0_sign ⟨τ, h⟩
  have s2 : (τ X'.κ0).im < 0 := X'.κ0_sign ⟨τ, h'⟩
  rcases X.κ0_xi with e | e <;> rcases X'.κ0_xi with e' | e'
  · rw [e, e', hξ]
  · rw [e, hξ] at s1
    rw [e', map_neg, Complex.neg_im] at s2
    linarith
  · rw [e, hξ, map_neg, Complex.neg_im] at s1
    rw [e'] at s2
    linarith
  · rw [e, e', hξ]
end GlobalTheory.FrameEquiv.LatMove
