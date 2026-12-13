-- Prove2me | solution 2 for Formalism.NG.epsMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:33:45.919813+00:00
-- url     : https://prove2.me/submissions/0a995f6d-136e-4a16-ac3c-af2d51ef39cc

import Mathlib
import Definitions.hex_0f.hex_d8.Def_Formalism_CharacterColumnKernels_Statement
import Definitions.hex_8c.hex_5a.Def_Formalism_CharacterColumnKernels_StatementMF
import Definitions.hex_8b.hex_1b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthEpsImgEqAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NG
universe u
variable {O OO : Type*} [CommRing O] [Ring OO] [Algebra O OO]
theorem solution {A B : Type*} [AddCommGroup A] [Module OO A] [Module O A]
    [IsScalarTower O OO A]
    [AddCommGroup B] [Module OO B] [Module O B] [IsScalarTower O OO B]
    (φ : A →ₗ[OO] B) (ε : OO) (x : epsImg O (M := A) ε) :
    ((epsMap (O := O) φ ε x : epsImg O (M := B) ε) : B) = φ x := by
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
