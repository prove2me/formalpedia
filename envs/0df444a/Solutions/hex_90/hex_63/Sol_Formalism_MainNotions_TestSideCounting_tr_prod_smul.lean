-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.tr_prod_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:27:40.036052+00:00
-- url     : https://prove2.me/submissions/0199d849-8a9f-4110-ae2f-5ad3d02ce5be

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_20.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (K : Type) [CommRing K] {k n : ℕ} (c : S → K) (F : S → MvPolynomial (Fin k × Fin n) K) :
    (∏ s, c s) • ∏ s, blockEmb K s (F s) = ∏ s, blockEmb K s (c s • F s) := by
  rw [smul_eq_C_mul, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_C_mul]
end Formalism.MainNotions.TestSideCounting
