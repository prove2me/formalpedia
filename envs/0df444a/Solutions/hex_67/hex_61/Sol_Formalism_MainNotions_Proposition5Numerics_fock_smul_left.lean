-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.fock_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:48:31.543807+00:00
-- url     : https://prove2.me/submissions/d7bb7376-74a3-4381-b987-4c9f693c32d2

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Definitions.hex_26.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickLem
import Theorems.hex_e6.hex_5d.Thm_Formalism_MainNotions_Proposition5Numerics_fock_eq_sum
import Theorems.hex_dc.hex_d5.Thm_Formalism_MainNotions_G_Joints_fock_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {σ τ : Type} {Kf : Type} [Field Kf]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (c : Kf) (F G : MvPolynomial σ Kf) : fock (c • F) G = c * fock F G := by
  rw [fock_eq_sum _ _ _ (Finset.Subset.refl _), fock_eq_sum F _ _ (Finset.Subset.refl _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_mul]; ring
end Formalism.MainNotions.Proposition5Numerics
