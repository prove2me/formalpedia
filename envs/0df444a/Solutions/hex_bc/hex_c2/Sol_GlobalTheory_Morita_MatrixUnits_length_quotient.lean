-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.length_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:11:07.418534+00:00
-- url     : https://prove2.me/submissions/3e1d4818-4e51-4010-b73a-754dc5eb3407

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
import Theorems.hex_6d.hex_cf.Thm_GlobalTheory_Morita_MatrixUnits_map_partEquiv_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution {L L' : Submodule R N} (hL : U.IsStable L) (hL' : U.IsStable L') (a : ι) :
    Module.length R (L ⧸ L'.comap L.subtype) =
      Fintype.card ι * Module.length R (U.cornerPart a L ⧸ (U.cornerPart a L').comap (U.cornerPart a L).subtype) := by
  rw [(Submodule.Quotient.equiv _ _ (U.partEquiv hL a) (U.map_partEquiv_comap hL hL' a)).length_eq,
    (Submodule.quotientPi _).length_eq, Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
end GlobalTheory.Morita.MatrixUnits
