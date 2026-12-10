-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.labMon_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:18:36.37277+00:00
-- url     : https://prove2.me/submissions/f191e572-7b4d-4e4e-baa6-66f4499da645

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Theorems.hex_99.hex_42.Thm_Formalism_MainNotions_Proposition5Numerics_sum_split
import Theorems.hex_ee.hex_b2.Thm_Formalism_G0_DetDividesP_sum_split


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (rho : TL J nL r × Fin (r + K) → ℕ) :
    labMon Fr hk nL rho = ∑ v : TL J nL r × Fin (r + K), Finsupp.single (tvar Fr hk nL v) (rho v) := by
  rw [labMon, sum_split, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  rfl
end Formalism.MainNotions.Proposition5Numerics
