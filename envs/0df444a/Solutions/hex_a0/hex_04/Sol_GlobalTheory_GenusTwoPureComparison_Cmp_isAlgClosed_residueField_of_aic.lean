-- Prove2me | solution 1 for GlobalTheory.GenusTwoPureComparison.Cmp.isAlgClosed_residueField_of_aic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:52.661459+00:00
-- url     : https://prove2.me/submissions/31db5d1a-236e-4316-a59a-184d18524a0c

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC
namespace GlobalTheory.GenusTwoPureComparison.Cmp
theorem _root_.solution {T : Type} [CommRing T] [IsLocalRing T] (hT : AIC T) :
    IsAlgClosed (IsLocalRing.ResidueField T) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hqp, hqd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.lifts_iff_coeff_lifts p |>.2 fun n => IsLocalRing.residue_surjective (p.coeff n)) hp
  have hdeg : 0 < q.natDegree := by
    rw [hqd]; exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  obtain ⟨a, ha⟩ := hT q hqm hdeg
  refine ⟨IsLocalRing.residue T a, ?_⟩
  rw [← hqp, Polynomial.eval_map, Polynomial.eval₂_at_apply, ha, map_zero]
end GlobalTheory.GenusTwoPureComparison.Cmp
