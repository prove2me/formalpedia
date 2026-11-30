-- Prove2me | solution 1 for GlobalTheory.T.cycle_list_perm_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:14:41.485893+00:00
-- url     : https://prove2.me/submissions/d09a5adf-6ed3-49d1-a497-32067fdbab2c

import Mathlib
import Definitions.hex_bf.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariant
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_ff.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariantStatement
import Theorems.hex_b0.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Num_numbers_list_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (V : Ideal (MRing ι F)) (l l' : List (K → ℤ)), l.Perm l' → intNumL F V l = intNumL F V l') ∧ (∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Z : Ideal (MRing ι O) → ℤ) (l l' : List (K → ℤ)), l.Perm l' → cycList Z l = cycList Z l') := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.numbers_list_perm | exact GlobalTheory.CompanionTheory.Ar.Num.numbers_list_perm | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.numbers_list_perm <;> assumption)
end _root_.GlobalTheory.T
