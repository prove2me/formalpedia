-- Prove2me | solution 3 for GroundTheory.ProfCoh.precompPos_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:31.606871+00:00
-- url     : https://prove2.me/submissions/aa723e8c-0148-43c1-af1e-0fff6ee45899

import Mathlib
import Definitions.hex_b3.hex_49.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGS
import Definitions.hex_fd.hex_c4.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.LocalField Function
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ)
theorem solution (f : SIdeleClassGroup S →* Multiplicative (ZMod n)) (x : IdeleGroup K) :
    precompPos S n f (SIdeleClassGroupPos.mk S x) = f (SIdeleClassGroup.mk S x) := by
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
  | (try unfold precompPos; try unfold SIdeleClassGroupPos.mk; try unfold SIdeleClassGroup.mk; first | rfl | simp_all | ring | omega | grind | aesop)
