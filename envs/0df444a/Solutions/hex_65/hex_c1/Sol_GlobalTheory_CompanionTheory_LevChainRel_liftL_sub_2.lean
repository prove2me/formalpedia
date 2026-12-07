-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LevChainRel.liftL_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:33:19.083931+00:00
-- url     : https://prove2.me/submissions/c533d348-f6a0-430e-845c-3502dd6aff88

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (A B : Module.End ℂ V) :
    (liftL n (A - B) : Module.End ℂ (Cq n V)) = (liftL n A : Module.End ℂ (Cq n V)) - liftL n B := by 
  first | rfl | exact map_sub _ _ _ | (ext; rfl) | (ext _ _; rfl)
