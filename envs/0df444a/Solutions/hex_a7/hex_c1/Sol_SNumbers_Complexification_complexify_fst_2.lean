-- Prove2me | solution 2 for SNumbers.Complexification.complexify_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:08.458581+00:00
-- url     : https://prove2.me/submissions/a2899aa8-cf3c-44e0-b7f6-475d3549a3ac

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
    (complexify S u).1 = S u.1 := by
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
