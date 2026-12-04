-- Prove2me | solution 1 for GlobalTheory.BChain.eq_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:34:56.116529+00:00
-- url     : https://prove2.me/submissions/a7567468-78f8-4c3f-9070-1ba5b5853009

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain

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
open WittVector Ideal
open GlobalTheory GlobalTheory.BChain
open GlobalTheory.Sandwich GlobalTheory.QLog
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {ε : PreTilt O p} (F : BFrame ε)
namespace GlobalTheory.BChain
theorem _root_.solution {x y x' y' : Ainf p O} (h : F.a x + F.τ * F.a y = F.a x' + F.τ * F.a y') :
    x - x' ∈ span {mu ε} ∧ y - y' ∈ span {(p : Ainf p O), mu ε} := by
  have h1 : F.τ ∣ F.a (x - x') := ⟨F.a (y' - y), by rw [map_sub, map_sub]; linear_combination h⟩
  obtain ⟨w, hw⟩ := (F.a_dvd _).1 h1
  refine ⟨mem_span_singleton'.2 ⟨w, by rw [hw, mul_comm]⟩, ?_⟩
  have hw' : F.a x - F.a x' = (p : F.B) * F.τ * F.a w := by
    rw [← map_sub, hw, map_mul, ← F.p_τ]
  have h2 : F.τ * F.a (y' - y - p * w) = 0 := by
    rw [map_sub, map_sub, map_mul, map_natCast]
    linear_combination -h + hw'
  obtain ⟨z, hz⟩ := (F.τ_mul _).1 h2
  exact mem_span_pair.2 ⟨-w, -z, by linear_combination hz⟩
end GlobalTheory.BChain
