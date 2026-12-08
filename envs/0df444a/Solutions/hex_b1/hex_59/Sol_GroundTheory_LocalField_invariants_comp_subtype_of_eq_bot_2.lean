-- Prove2me | solution 2 for GroundTheory.LocalField.invariants_comp_subtype_of_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:36.3725+00:00
-- url     : https://prove2.me/submissions/af9470ae-d64a-4256-9ce7-fd14724d9b37

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {H V : Type*} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
omit [Fintype H] [FiniteDimensional ℂ V]
theorem solution (ρ : Representation ℂ H V) {S : Subgroup H} (hS : S = ⊥) :
    invariants (ρ.comp S.subtype) = ⊤ := by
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
  | (try unfold invariants; try unfold comp; try unfold S.subtype; first | rfl | simp_all | ring | omega | grind | aesop)
