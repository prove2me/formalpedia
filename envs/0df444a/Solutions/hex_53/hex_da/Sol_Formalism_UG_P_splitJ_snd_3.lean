-- Prove2me | solution 3 for Formalism.UG.P.splitJ_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:59.403533+00:00
-- url     : https://prove2.me/submissions/f40d7951-6de8-46e6-94dd-37bc491a76ae

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.UG Formalism.UG.P
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
theorem solution (J₁ : Matrix n n R) : (splitJ J₁).map Prod.snd = J₁ᵀ := by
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
  | (try unfold splitJ; try unfold map; try unfold Prod.snd; first | rfl | simp_all | ring | omega | grind | aesop)
