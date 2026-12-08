-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.UpFBr.Pl.chi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:00.24948+00:00
-- url     : https://prove2.me/submissions/8bde295e-f829-404f-bdde-5ca0eca74ada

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
variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℤ_[l] R]
theorem solution (τ : OE →+* R) (s : ℤ_[l] ⊗[ℤ] OE) : chi τ s = residue R (tauX τ s) := by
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
  | (try unfold chi; try unfold residue; try unfold tauX; first | rfl | simp_all | ring | omega | grind | aesop)
