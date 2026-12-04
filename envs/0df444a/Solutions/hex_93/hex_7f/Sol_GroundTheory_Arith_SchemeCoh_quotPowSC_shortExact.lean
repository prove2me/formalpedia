-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.quotPowSC_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:43.204921+00:00
-- url     : https://prove2.me/submissions/bcd4f7c6-d17c-4cd3-b07d-a770c6903b69

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal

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
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (n : ℕ) : (quotPowSC I F n).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := by change Mono (idealPowι I F (n + 1)); infer_instance
  epi_g := by change Epi (quotPowπ I F n); infer_instance
end GroundTheory.Arith.SchemeCoh
