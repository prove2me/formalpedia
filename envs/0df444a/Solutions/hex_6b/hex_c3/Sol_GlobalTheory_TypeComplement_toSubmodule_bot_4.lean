-- Prove2me | solution 4 for GlobalTheory.TypeComplement.toSubmodule_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:01:43.321483+00:00
-- url     : https://prove2.me/submissions/620949ff-d898-4df7-9e42-1270f22a2209

import Mathlib
import Definitions.hex_df.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplementWithoutCommonIrreducibleTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TypeComplement
variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
theorem solution : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := by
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
  | (try unfold Subrepresentation; try unfold toSubmodule; first | rfl | simp_all | ring | omega | grind | aesop)
