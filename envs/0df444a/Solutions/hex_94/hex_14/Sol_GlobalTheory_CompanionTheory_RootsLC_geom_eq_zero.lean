-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootsLC.geom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:07:45.059174+00:00
-- url     : https://prove2.me/submissions/b23a4bc5-3a19-474d-b45f-f1f6f488accd

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity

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
namespace GlobalTheory.CompanionTheory.RootsLC
theorem _root_.solution {u : O} {q : ℕ} (hu : u ^ q = 1) (hne : u ≠ 1) :
    ∑ i ∈ Finset.range q, u ^ i = 0 := by
  have h := geom_sum_mul u q
  rw [hu, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hne)
end GlobalTheory.CompanionTheory.RootsLC
