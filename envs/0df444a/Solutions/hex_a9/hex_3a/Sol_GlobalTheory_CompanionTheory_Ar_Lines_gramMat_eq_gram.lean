-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.gramMat_eq_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:14.733485+00:00
-- url     : https://prove2.me/submissions/ce265da0-0c20-44d9-9cc6-1eb0861fa8e2

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_45.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMatrixPosDefConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines
namespace GlobalTheory.CompanionTheory.Ar.Lines
theorem _root_.solution {L : Type} [Field L] [NumberField L] (B : HermitianBundle.{0} L)
    (σ : L →+* ℂ) {i : ℕ} (f : Fin i → B.carrier) :
    gramMat B σ f = Matrix.gram ℂ (fun a => fibreVec B.metric σ (f a)) := by
  rfl
end GlobalTheory.CompanionTheory.Ar.Lines
