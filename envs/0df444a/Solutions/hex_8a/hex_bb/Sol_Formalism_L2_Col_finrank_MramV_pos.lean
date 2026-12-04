-- Prove2me | solution 1 for Formalism.L2.Col.finrank_MramV_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T12:10:26.325939+00:00
-- url     : https://prove2.me/submissions/7fcceda3-f609-4e61-a642-0c74ecfd79ba

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_b9.hex_79.Thm_Formalism_L2_Col_finrank_MramV_mul
import Theorems.hex_42.hex_5f.Thm_Formalism_L2_Col_finrank_MfV_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word)
    (hT : 2 < Pr.T u) : 0 < finrank X.K (MramV W Ch u) := by
  have h := finrank_MramV_mul W Ch hX hPr hbig u
  have hM := finrank_MfV_pos W Ch hX hPr hbig u
  have hpos : 0 < finrank X.K (MfV W Ch u) * (Pr.T u - 2) ^ X.f :=
    Nat.mul_pos hM (pow_pos (by omega) _)
  rw [← h] at hpos
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
end Formalism.L2.Col
