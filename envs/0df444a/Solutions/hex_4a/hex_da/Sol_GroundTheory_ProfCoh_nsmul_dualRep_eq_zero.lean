-- Prove2me | solution 1 for GroundTheory.ProfCoh.nsmul_dualRep_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:06:04.517195+00:00
-- url     : https://prove2.me/submissions/6fbcfd71-a60e-4ed9-866d-04fef4130c10

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
variable {D M : Rep.{u} (ULift.{u} ℤ) G}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hD : ∀ d : D, n • d = 0) (f : dualRep D M) : n • f = 0 := by
  let f' : M →ₗ[ULift.{u} ℤ] D := f
  change n • f' = 0
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.smul_apply, hD, LinearMap.zero_apply]
end GroundTheory.ProfCoh
