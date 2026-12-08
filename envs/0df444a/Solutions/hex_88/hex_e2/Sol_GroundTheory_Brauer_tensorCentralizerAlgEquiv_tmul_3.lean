-- Prove2me | solution 3 for GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:25:56.860734+00:00
-- url     : https://prove2.me/submissions/527aced1-223b-4a3c-bee4-66f4d521355e

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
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
open TensorProduct Module
open SkolemNoether
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] (B : Subalgebra K A)
open CentralizerModule
variable [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] [IsSimpleRing B]
variable [Algebra.IsCentral K B]
theorem solution (b : B) (c : Subalgebra.centralizer K (B : Set A)) :
    tensorCentralizerAlgEquiv B (b ⊗ₜ[K] c) = (b : A) * c := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
