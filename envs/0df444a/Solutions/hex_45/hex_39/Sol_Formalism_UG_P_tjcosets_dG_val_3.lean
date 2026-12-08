-- Prove2me | solution 3 for Formalism.UG.P.tjcosets_dG_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:12:35.483766+00:00
-- url     : https://prove2.me/submissions/d6da988b-4921-4bd2-9a68-a4e0a2a6b281

import Definitions.hex_ad.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_TjcosetsFF
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_a5.hex_5c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_TjcosetsLoc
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
open Formalism.UG
variable {L : Type} [Field L]
variable (O : Subring L) [IsLocalRing O]
variable {O}
theorem solution (n j : ℕ) (ϖ : L) (hϖ : ϖ ≠ 0) :
    ((tjcosets_dG n j ϖ hϖ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = diagJ n ϖ j := by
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
  | (try unfold diagJ; first | rfl | simp_all | ring | omega | grind | aesop)
