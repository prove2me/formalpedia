-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.HT.LatMult.pullAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:34.139827+00:00
-- url     : https://prove2.me/submissions/6cf4d2df-a19f-4d72-8130-2f279da6c454

import Mathlib
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Definitions.hex_4c.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceBasisExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatMult
open Module
variable {E : Type} [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
  (k : Type) [Field k]
variable {X k}
theorem solution (a : 𝓞 E) (c : X →+ k) (x : X) : pullAct X k a c x = c (a • x) := by 
  rfl
