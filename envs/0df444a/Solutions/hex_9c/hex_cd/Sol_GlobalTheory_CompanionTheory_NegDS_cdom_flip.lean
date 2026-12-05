-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NegDS.cdom_flip
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:23:28.373533+00:00
-- url     : https://prove2.me/submissions/b89f7ca0-8ad3-4f8d-904e-5dec437332ab

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_33.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlipUSymmCont
import Theorems.hex_5b.hex_78.Thm_GlobalTheory_CompanionTheory_NegDS_sign_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NegDS
variable {n : ℕ} {ε ε' : Fin n → Bool}
theorem solution (he : ∀ a, ε' a = !ε a) (μ Λ : Fin n → ℝ) : Formalism.MainNotions.S.CDom ε' μ Λ ↔ Formalism.MainNotions.S.CDom ε μ Λ := by
  simp only [Formalism.MainNotions.S.CDom, sign_eq_iff he]
