-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.pow_dvd_FF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:39:30.496185+00:00
-- url     : https://prove2.me/submissions/294986c9-0678-4560-a88b-28ae150501ba

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
import Theorems.hex_17.hex_e9.Thm_GlobalTheory_CompanionTheory_LogAlgPf_map_Lg
import Theorems.hex_e8.hex_50.Thm_GlobalTheory_CompanionTheory_LogAlgPf_Lg_eq_truncEval
import Theorems.hex_32.hex_df.Thm_GroundTheory_PAdicHodge_truncEval_log_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]
namespace GlobalTheory.CompanionTheory.LogAlgPf
theorem _root_.solution {R : Type*} [CommRing R] [Algebra ℚ R] {t a b : R} (ha : t ∣ a) (hb : t ∣ b)
    (M : ℕ) : t ^ (M + 1) ∣ FF M a b := by
  set J : Ideal R := Ideal.span {t ^ (M + 1)} with hJ
  have hpow : ∀ u : R, t ∣ u → (Ideal.Quotient.mk J u) ^ (M + 1) = 0 := by
    intro u hu
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd hu _
  have hz : t ∣ a + b + a * b := dvd_add (dvd_add ha hb) (ha.mul_right b)
  have key := truncEval_log_mul (hpow a ha) (hpow b hb) (hpow _ hz) (by
    rw [map_add, map_add, map_mul]; ring)
  rw [Lg_eq_truncEval, Lg_eq_truncEval, Lg_eq_truncEval, ← map_Lg, ← map_Lg, ← map_Lg, ← map_add,
    Ideal.Quotient.eq] at key
  have : FF M a b ∈ J := by
    have e : FF M a b = large₂ M (a + b + a * b) - (large₂ M a + large₂ M b) := by unfold FF; ring
    rw [e]; exact key
  rwa [hJ, Ideal.mem_span_singleton] at this
end GlobalTheory.CompanionTheory.LogAlgPf
