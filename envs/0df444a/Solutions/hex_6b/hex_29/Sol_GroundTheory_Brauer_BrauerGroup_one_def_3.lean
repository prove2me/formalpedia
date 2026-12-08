-- Prove2me | solution 3 for GroundTheory.Brauer.BrauerGroup.one_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:19:09.084831+00:00
-- url     : https://prove2.me/submissions/c5290798-f593-4cb1-8dbf-502e410cb879

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct
universe u v w
variable (K : Type u) [Field K]
variable {K}
theorem solution : (1 : BrauerGroup.{u, u} K) = ⟦oneCSA K⟧ := by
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
  | (try unfold BrauerGroup; try unfold oneCSA; first | rfl | simp_all | ring | omega | grind | aesop)
