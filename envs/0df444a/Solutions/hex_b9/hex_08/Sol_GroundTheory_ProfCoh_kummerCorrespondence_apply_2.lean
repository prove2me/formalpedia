-- Prove2me | solution 2 for GroundTheory.ProfCoh.kummerCorrespondence_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:47.329602+00:00
-- url     : https://prove2.me/submissions/a53a83e8-44f1-4aad-9d2c-d6003570c259

import Mathlib
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_8d.hex_96.Def_GroundTheory_ProfiniteCohomology_KummerFinite
import Definitions.hex_61.hex_fe.Def_GroundTheory_ProfiniteCohomology_KummerCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open Polynomial IntermediateField
variable (K : Type*) [Field K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
variable (Ω : Type*) [Field Ω] [Algebra K Ω]
theorem solution [IsSepClosed Ω] (Δ : Subgroup (UnitsModPow K n)) :
    (kummerCorrespondence K n Ω Δ : IntermediateField K Ω) = kummerField K n Ω Δ := by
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
  | (try unfold IntermediateField; try unfold kummerField; first | rfl | simp_all | ring | omega | grind | aesop)
