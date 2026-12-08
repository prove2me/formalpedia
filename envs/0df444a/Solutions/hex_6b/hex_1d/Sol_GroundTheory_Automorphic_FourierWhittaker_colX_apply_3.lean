-- Prove2me | solution 3 for GroundTheory.Automorphic.FourierWhittaker.colX_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:29.241958+00:00
-- url     : https://prove2.me/submissions/64d43b34-e6c6-461f-bfe6-a32f6d25b9b3

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {n : ℕ} {R : Type*} [CommRing R]
theorem solution (k : ℕ) (x : Fin k → R) (p : Pos n) :
    colX k x p = if h : p.1.2.val = k then
      x ⟨p.1.1.val, by have := p.2; rw [Fin.lt_def] at this; omega⟩ else 0 := by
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
  | (try unfold Fin.lt_def; try unfold this; try unfold omega; first | rfl | simp_all | ring | omega | grind | aesop)
