-- Prove2me | solution 1 for GlobalTheory.FinPtsAway.bdd_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T03:06:15.189655+00:00
-- url     : https://prove2.me/submissions/9ffaf44e-3fc3-40dc-9c32-cce92aefe6e5

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_81.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayPStatement
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFiniteAdelesAwayPBoundedDenominatorsStatement
import Definitions.hex_2e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulRatEqIntOfIntegralAwayStatement
import Definitions.hex_ca.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BtOrderEqTopOfEtale
import Theorems.hex_94.hex_5b.Thm_GlobalTheory_FinPtsAway_bdd_at_places
import Theorems.hex_43.hex_6c.Thm_GlobalTheory_FinPtsAway_rat_of_integral_away
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinPtsAway
namespace GlobalTheory.FinPtsAway
theorem _root_.solution (p : ℕ) [Fact p.Prime] (Q : Set (AfP p)) (hQ : IsCompact Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ q : ℚ, algebraMap ℚ (AfP p) q ∈ Q → ∃ m : ℕ, ∃ z : ℤ, (p : ℚ) ^ m * D * q = z := by
  obtain ⟨D, hD, hQD⟩ := bdd_at_places p Q hQ
  refine ⟨D, hD, fun q hq => ?_⟩
  obtain ⟨m, z, hz⟩ := rat_of_integral_away p (D * q) fun v => by
    have := hQD _ hq v
    rwa [← map_natCast (algebraMap ℚ (AfP p)), ← map_mul, (AfP.eval v).commutes] at this
  exact ⟨m, z, by rw [← hz, mul_assoc]⟩
end GlobalTheory.FinPtsAway
