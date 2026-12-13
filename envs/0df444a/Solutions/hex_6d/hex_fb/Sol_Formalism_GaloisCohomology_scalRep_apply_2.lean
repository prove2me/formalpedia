-- Prove2me | solution 2 for Formalism.GaloisCohomology.scalRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:54.373173+00:00
-- url     : https://prove2.me/submissions/87bf6168-2d1e-4e72-b457-7c48c73f51c9

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Representation ReciprocityTheory.Gal Formalism.ConjugateSelfDual
open Formalism Formalism.GaloisCohomology
theorem solution {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] (M : Type*)
    [AddCommGroup M] [Module R M] (ψ : Γ →* Rˣ) (g : Γ) (m : M) :
    scalRep M ψ g m = ((ψ g : Rˣ) : R) • m := by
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
