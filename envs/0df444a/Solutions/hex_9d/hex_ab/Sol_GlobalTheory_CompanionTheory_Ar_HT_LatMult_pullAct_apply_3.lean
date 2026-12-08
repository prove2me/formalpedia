-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.HT.LatMult.pullAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:34:31.857432+00:00
-- url     : https://prove2.me/submissions/c61509ae-ae4a-49f9-a2fd-fa2659cdb5c9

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pullAct; first | rfl | simp_all | ring | omega | grind | aesop)
