-- Prove2me | solution 3 for Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:33.300157+00:00
-- url     : https://prove2.me/submissions/27b3bbb4-d8f6-463f-8f78-b713ab7c86f9

import Definitions.hex_64.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
theorem solution (E : GLOps n K V) (E' : GLOps n K V') (a b : Fin n) (f : V →ₗ[K] V') (x : V) :
    homRepresentation E E' a b f x = E' a b (f x) - f (E a b x) := by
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
