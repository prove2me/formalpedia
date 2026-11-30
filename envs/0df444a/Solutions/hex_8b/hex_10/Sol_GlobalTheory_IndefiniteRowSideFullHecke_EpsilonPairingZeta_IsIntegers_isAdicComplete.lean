-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsIntegers.isAdicComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:20:08.373081+00:00
-- url     : https://prove2.me/submissions/5c76d662-6edc-4401-8f66-27a1275a6fcb

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Theorems.hex_4b.hex_fa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_pow_dvd_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
namespace IsIntegers
theorem _root_.solution [CompleteSpace C] (H : IsIntegers O C) :
    IsAdicComplete (span {(p : O)}) O := by
  have hm : ∀ (n : ℕ) (a b : O), a ≡ b [SMOD (span {(p : O)} ^ n • ⊤ : Submodule O O)] ↔
      ‖algebraMap O C a - algebraMap O C b‖ ≤ (p : ℝ)⁻¹ ^ n := fun n a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, H.pow_dvd_iff, map_sub]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : Filter.Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h1)
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have h2 : ‖algebraMap O C x - algebraMap O C 0‖ ≤ 0 :=
      ge_of_tendsto' ht fun n => (hm n x 0).1 (hx n)
    exact H.inj (sub_eq_zero.1 (norm_le_zero_iff.1 h2))
  · have hc : CauchySeq fun n => algebraMap O C (f n) :=
      cauchySeq_of_le_tendsto_0' _ (fun n m hnm => by
        rw [dist_eq_norm]; exact (hm n _ _).1 (hf hnm)) ht
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    obtain ⟨l, rfl⟩ := (H.mem_iff L).2
      (le_of_tendsto' hL.norm fun n => (H.mem_iff _).1 ⟨f n, rfl⟩)
    refine ⟨l, fun n => (hm n _ _).2 ?_⟩
    refine le_of_tendsto (hL.const_sub (algebraMap O C (f n))).norm ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hm' using (hm n _ _).1 (hf hm')
end IsIntegers
end GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
