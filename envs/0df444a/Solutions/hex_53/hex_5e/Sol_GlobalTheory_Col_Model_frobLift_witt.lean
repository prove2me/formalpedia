-- Prove2me | solution 1 for GlobalTheory.Col.Model.frobLift_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:49:04.593796+00:00
-- url     : https://prove2.me/submissions/88fa4bff-5352-468f-80d0-36b26c9705d3

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
namespace GlobalTheory.Col.Model
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] :
    FrobLift (WittVector p k) p (WittVector.frobeniusEquiv p k) where
  dom := inferInstance
  prime := (WittVector.irreducible p).prime
  complete := inferInstance
  frob := by
    intro x
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    have : (WittVector.constantCoeff : WittVector p k →+* k) (WittVector.frobeniusEquiv p k x - x ^ p) = 0 := by
      rw [map_sub, map_pow]
      simp [WittVector.frobeniusEquiv, WittVector.coeff_frobenius_charP]
    simpa using this
  perfect := by
    intro x
    obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p)).2 (x.coeff 0)
    refine ⟨WittVector.teichmuller p y, ?_⟩
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    have : (WittVector.constantCoeff : WittVector p k →+* k) (WittVector.teichmuller p y ^ p - x) = 0 := by
      rw [map_sub, map_pow]
      simpa [sub_eq_zero] using hy
    simpa using this
end GlobalTheory.Col.Model
