-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootsLC.proj_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:12:24.480264+00:00
-- url     : https://prove2.me/submissions/ec37418d-a565-4494-b8a6-a2d1569eb3e4

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
import Theorems.hex_94.hex_14.Thm_GlobalTheory_CompanionTheory_RootsLC_geom_eq_zero
import Theorems.hex_ee.hex_26.Thm_GlobalTheory_CompanionTheory_RootsLC_pow_inv_eq_one
import Theorems.hex_3c.hex_54.Thm_GlobalTheory_CompanionTheory_RootsLC_proj_mul_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC
variable {O S : Type*} [CommRing O] [IsDomain O] [CommRing S]
variable (φ : O →+* S) {ζ ω : O} {q : ℕ} {z : S}
namespace GlobalTheory.CompanionTheory.RootsLC
theorem _root_.solution (hq : IsPrimitiveRoot ζ q) (hω : ζ * ω = 1) (hz : z ^ q = 1) {j k : ℕ}
    (hj : j < q) (hk : k < q) (hjk : j ≠ k) :
    proj φ ω q z j * proj φ ω q z k = 0 := by
  have hq1 := hq.pow_eq_one
  have hu : (ζ ^ k * ω ^ j) ^ q = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k q, mul_comm j q, pow_mul, pow_mul, hq1,
      pow_inv_eq_one hq1 hω, one_pow, one_pow, one_mul]
  have hne : ζ ^ k * ω ^ j ≠ 1 := by
    intro h
    have h3 : ζ ^ j * ω ^ j = 1 := by rw [← mul_pow, hω, one_pow]
    have : ζ ^ j = ζ ^ k := by linear_combination (-ζ ^ j) * h + ζ ^ k * h3
    exact hjk (hq.pow_inj hj hk this)
  rw [proj_mul_proj φ hq1 hω hz, geom_eq_zero hu hne, map_zero, zero_mul]
end GlobalTheory.CompanionTheory.RootsLC
