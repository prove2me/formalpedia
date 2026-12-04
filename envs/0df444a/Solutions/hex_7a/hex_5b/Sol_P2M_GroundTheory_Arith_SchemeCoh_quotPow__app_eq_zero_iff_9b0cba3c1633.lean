-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_quotPow__app_eq_zero_iff_9b0cba3c1633
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:34.808398+00:00
-- url     : https://prove2.me/submissions/a9792c9c-68da-4a8f-8360-fe129e529f89

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Theorems.hex_19.hex_52.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_idealPow__app_7f80f50bdee3
import Theorems.hex_4f.hex_d1.Thm_GroundTheory_Arith_SchemeCoh_mem_range_app_iff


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
variable [F.IsQuasicoherent]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) (n : ℕ) (m : Γ(F, V)) :
    (quotPowπ I F n).app V m = 0 ↔
      m ∈ (Ideal.map (toFunctions V) (I ^ (n + 1)) • ⊤ : Submodule Γ(X, V) Γ(F, V)) := by
  rw [← mem_range_app_iff _ hV, range_idealPowι_app I F hV]
  rfl
end GroundTheory.Arith.SchemeCoh
