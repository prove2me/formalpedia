-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.UpFBr.Pl.tauX_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:31.633613+00:00
-- url     : https://prove2.me/submissions/f41bebb3-5e31-4c67-87c4-21fbb5f2e7b3

import Definitions.hex_ff.hex_bd.Def_Formalism_LocalToGlobal_CharacterGerms_CompleteOfBasis
import Definitions.hex_39.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_DetNeZeroOfChars
import Definitions.hex_2e.hex_3a.Def_Formalism_LocalToGlobal_CharacterGerms_NatCastMulTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct IsLocalRing
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.UpFBr Formalism.L2.FormalSeriesBounds.UpFBr.Pl
variable {l : ℕ} [Fact l.Prime] {OE : Type} [CommRing OE]
theorem solution {R : Type} [CommRing R] [Algebra ℤ_[l] R] (τ : OE →+* R) (z : ℤ_[l]) (x : OE) :
    tauX τ (z ⊗ₜ x) = algebraMap ℤ_[l] R z * τ x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold tauX; try unfold algebraMap; first | rfl | omega | ring | norm_num | simp_all | grind)
