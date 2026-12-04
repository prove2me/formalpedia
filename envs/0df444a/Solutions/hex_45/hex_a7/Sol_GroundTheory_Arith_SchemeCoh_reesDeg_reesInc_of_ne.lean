-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.reesDeg_reesInc_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:45.434697+00:00
-- url     : https://prove2.me/submissions/0d5662b3-edeb-4a01-ae0f-677a7f338826

import Mathlib
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
import Definitions.hex_39.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CechFamily
import Definitions.hex_d3.hex_6e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegree
import Theorems.hex_f9.hex_84.Thm_P2M_GroundTheory_Arith_SchemeCoh_idealPow__reesDeg_11a749397820
import Theorems.hex_5d.hex_34.Thm_GroundTheory_Arith_SchemeCoh_reesCoef_reesInc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [F.IsQuasicoherent]
variable (hF : IsCoherent F)
variable {V : X.Opens} (hV : IsAffineOpen V)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {n k : ℕ} (h : n ≠ k) (g : Γ(idealPow I F n, V)) :
    reesDeg I hF hV k (reesInc I hF hV n g) = 0 := by
  apply idealPowι_app_injective I k
  rw [idealPowι_reesDeg, reesCoef_reesInc, if_neg h, map_zero]
end GroundTheory.Arith.SchemeCoh
