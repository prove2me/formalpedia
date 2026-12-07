-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ModP.mem_qAlg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:04.901308+00:00
-- url     : https://prove2.me/submissions/7e260d2f-38d8-4240-986e-338392dc08d4

import Mathlib
import Definitions.hex_7e.hex_0d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_OppositeCellIntegration
import Definitions.hex_c6.hex_3d.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaar
import Definitions.hex_85.hex_17.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinLie
import Definitions.hex_32.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QMatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GroundTheory.Automorphic
open scoped InnerProductSpace Topology ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModP
variable {n a : ℕ}
theorem solution {ε : Fin n → Bool} {W : Flag n a} {Y : Matrix (Fin n) (Fin n) ℂ} :
    Y ∈ qAlg ε W ↔ ∀ i, ∀ y ∈ W i, Y *ᵥ y ∈ W i ∧ jAdj ε Y *ᵥ y ∈ W i := by 
  exact Iff.rfl
