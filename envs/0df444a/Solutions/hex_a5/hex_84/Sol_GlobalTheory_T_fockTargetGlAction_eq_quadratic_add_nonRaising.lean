-- Prove2me | solution 1 for GlobalTheory.T.fockTargetGlAction_eq_quadratic_add_nonRaising
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:31:45.67161+00:00
-- url     : https://prove2.me/submissions/8f9c01de-2bf5-4960-8b45-6b9817153968

import Mathlib
import Definitions.hex_4a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockTargetGlActionEqQuadraticAddNonRaising
import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_b4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockTargetGlActionEqQuadraticAddNonRaisingStatement
import Theorems.hex_e7.hex_e7.Thm_GlobalTheory_Chain_FockTDec_fockT_decomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (a b : ℕ) (τ : D.what₂.Tau) (ε : Fin a → Bool) (ε' : Fin b → Bool) (Y : Matrix (Fin b) (Fin b) ℂ), 0 < a → (∃ i l, ε' i ≠ ε' l ∧ Y i l ≠ 0 ∧ Y l i ≠ 0) → ∃ (Q : PolF D b a) (L : Module.End ℂ (PolF D b a)), Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧ (∀ P, (L P).totalDegree ≤ P.totalDegree) ∧ GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.fockT τ ε ε' Y = LinearMap.mulLeft ℂ Q + L := by
  first | exact @GlobalTheory.Chain.FockTDec.fockT_decomp | exact GlobalTheory.Chain.FockTDec.fockT_decomp | (intros; apply GlobalTheory.Chain.FockTDec.fockT_decomp <;> assumption)
