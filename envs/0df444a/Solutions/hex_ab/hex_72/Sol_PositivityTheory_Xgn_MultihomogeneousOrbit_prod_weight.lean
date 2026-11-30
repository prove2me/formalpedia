-- Prove2me | solution 1 for PositivityTheory.Xgn.MultihomogeneousOrbit.prod_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:49.178171+00:00
-- url     : https://prove2.me/submissions/5482bfa1-78a9-44dc-b078-7462a20e99db

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_8f.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RelevantPrimeOrbitClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MultihomogeneousOrbit
open GroundTheory.Heights₂.Heights.NumbersDVR
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
namespace PositivityTheory.Xgn.MultihomogeneousOrbit
theorem _root_.solution (d : (Σ k, ι k) →₀ ℕ) :
    (d.prod fun v n => (X v.1 : MvPolynomial K ℂ) ^ n) =
      ∏ k, (X k : MvPolynomial K ℂ) ^ (Finsupp.weight (blockWeight ι) d k) := by
  refine Finsupp.induction d ?_ ?_
  · simp
  · intro v b f _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    have h1 : ((Finsupp.single v b).prod fun x n => (X x.1 : MvPolynomial K ℂ) ^ n) = X v.1 ^ b :=
      Finsupp.prod_single_index (pow_zero _)
    rw [h1, ih, map_add]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    simp [blockWeight, Pi.single_apply, Finsupp.weight_apply]
end PositivityTheory.Xgn.MultihomogeneousOrbit
