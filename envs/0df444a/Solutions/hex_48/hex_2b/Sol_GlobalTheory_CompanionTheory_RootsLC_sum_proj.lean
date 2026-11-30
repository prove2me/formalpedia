-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootsLC.sum_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:09:44.209367+00:00
-- url     : https://prove2.me/submissions/ec033c51-ee8b-453a-8f7e-ee3cabc5e0ca

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
import Theorems.hex_94.hex_14.Thm_GlobalTheory_CompanionTheory_RootsLC_geom_eq_zero
import Theorems.hex_ee.hex_26.Thm_GlobalTheory_CompanionTheory_RootsLC_pow_inv_eq_one
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC
variable {O S : Type*} [CommRing O] [IsDomain O] [CommRing S]
variable (φ : O →+* S) {ζ ω : O} {q : ℕ} {z : S}
namespace GlobalTheory.CompanionTheory.RootsLC
theorem _root_.solution (hq : IsPrimitiveRoot ζ q) (hq0 : 0 < q) (hω : ζ * ω = 1) :
    ∑ k ∈ Finset.range q, proj φ ω q z k = (q : S) := by
  have hq1 := hq.pow_eq_one
  have hω1 := pow_inv_eq_one hq1 hω
  have e : ∀ k, proj φ ω q z k = ∑ i ∈ Finset.range q, z ^ i * φ ((ω ^ i) ^ k) := by
    intro k
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, map_pow, map_pow, ← pow_mul, ← pow_mul, mul_comm k i]
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← map_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hq0)]
  · simp
  · intro i hi hi0
    have hi' := Finset.mem_range.1 hi
    have hu : (ω ^ i) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω1, one_pow]
    have hne : ω ^ i ≠ 1 := by
      intro h
      have h3 : ζ ^ i * ω ^ i = 1 := by rw [← mul_pow, hω, one_pow]
      rw [h, mul_one] at h3
      exact hi0 (Nat.eq_zero_of_dvd_of_lt (hq.dvd_of_pow_eq_one i h3) hi' |>.symm ▸ rfl)
    rw [geom_eq_zero hu hne, map_zero, mul_zero]
end GlobalTheory.CompanionTheory.RootsLC
