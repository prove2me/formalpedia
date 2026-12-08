-- Prove2me | solution 3 for Formalism.MainNotions.G.ExtremalProjector.ppFac_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:00:54.183267+00:00
-- url     : https://prove2.me/submissions/2cfb5eec-c400-4400-9473-112b50629a92

import Definitions.hex_f8.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorOfReducibility
import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem solution (E : GLOps n K V) (mu : Fin n → ℤ) (a b : Fin n) (T : ℕ) :
    ppFac E mu a b T = pf E a b (mu a - mu b + ((b : ℤ) - (a : ℤ))).toNat T := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toNat; first | rfl | omega | ring | norm_num | simp_all | grind)
