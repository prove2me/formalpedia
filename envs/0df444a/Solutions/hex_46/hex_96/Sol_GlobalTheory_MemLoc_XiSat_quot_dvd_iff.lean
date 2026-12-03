-- Prove2me | solution 1 for GlobalTheory.MemLoc.XiSat.quot_dvd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:00:46.655881+00:00
-- url     : https://prove2.me/submissions/012ccdbe-b0ea-49d4-9c0e-c33db44ad8fe

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_97.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvdStatement
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjectiveStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineXiPowSaturatedQuotientComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.XiSat
variable {R : Type} [CommRing R]
namespace GlobalTheory.MemLoc.XiSat
theorem _root_.solution (p y : R) (k : ℕ) (a : R) :
    (Ideal.Quotient.mk (Ideal.span {y}) p) ^ k ∣ Ideal.Quotient.mk (Ideal.span {y}) a ↔
      ∃ b c, a = y * b + p ^ k * c := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hc
    obtain ⟨b, hb⟩ := hc
    exact ⟨b, c, by linear_combination hb⟩
  · rintro ⟨b, c, rfl⟩
    refine ⟨Ideal.Quotient.mk _ c, ?_⟩
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨b, by ring⟩
end GlobalTheory.MemLoc.XiSat
