-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfFil.map_eq_zero_of_mem_span_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:50.055696+00:00
-- url     : https://prove2.me/submissions/db3ddcf2-b655-4571-b8e9-575a544ce463

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_0b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSpanDividedPowers
import Definitions.hex_de.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimePowAnnihilatorReductionStatement
import Definitions.hex_34.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrimeStatement
import Definitions.hex_f4.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftSurjectiveKernelLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
namespace GlobalTheory.CompanionTheory.PerfFil
theorem _root_.solution {T B : Type*} [CommRing T] [CommRing B] (p n : ℕ) (f : T →+* B)
    (hp : (p : B) ^ n = 0) {z : T} (hz : z ∈ Ideal.span {(p : T) ^ n}) : f z = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  rw [map_mul, map_pow, map_natCast, hp, mul_zero]
end GlobalTheory.CompanionTheory.PerfFil
