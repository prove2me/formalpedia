-- Prove2me | solution 1 for GlobalTheory.ExpChoice.zpow_exponent_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:43.483982+00:00
-- url     : https://prove2.me/submissions/3cdca5fe-1772-4a5e-a74b-d519867b025b

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibre
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ExpChoice
variable {X : Scheme.{0}} [IsIntegral X]
namespace GlobalTheory.ExpChoice
theorem _root_.solution {K : Type} [Field K] {p : K} (hp : p ≠ 0) (u v : K) (m t n : ℤ) (M : ℕ) :
    (u * p ^ m) ^ n * ((v * p ^ t) ^ M)⁻¹ = (u ^ n * (v ^ (M : ℤ))⁻¹) * p ^ (m * n - t * M) := by
  rw [← zpow_natCast (v * p ^ t), zpow_sub₀ hp, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
    mul_inv, mul_comm t]
  ring
end GlobalTheory.ExpChoice
