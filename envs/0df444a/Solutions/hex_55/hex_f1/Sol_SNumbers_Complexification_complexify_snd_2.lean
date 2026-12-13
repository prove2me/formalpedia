-- Prove2me | solution 2 for SNumbers.Complexification.complexify_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:08.458397+00:00
-- url     : https://prove2.me/submissions/03ab6757-f87b-4935-b7bd-e9b65b71d2b6

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Module
public import Definitions.hex_32.hex_32.Def_BasicResults_Spectral_Complexification
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open RCLike Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open SNumbers
open SNumbers.Complexification
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
theorem solution (S : H₁ →L[ℝ] H₂) (u : Complexification H₁) :
    (complexify S u).2 = S u.2 := by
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
  | (try unfold complexify; first | rfl | simp_all | ring | omega | grind | aesop)
