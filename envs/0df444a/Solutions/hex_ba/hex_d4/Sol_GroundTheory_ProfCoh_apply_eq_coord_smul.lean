-- Prove2me | solution 1 for GroundTheory.ProfCoh.apply_eq_coord_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:49:00.252082+00:00
-- url     : https://prove2.me/submissions/36045b41-43b5-48d6-a90c-4f37e2543ea2

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Representation MulAction
open scoped TensorProduct
universe u
noncomputable section
variable {k G : Type u} [Field k] [Group G] (T M : Rep.{u} k G)
namespace GroundTheory.ProfCoh
theorem _root_.solution (b : Module.Basis (Fin 1) k T) (A : T →ₗ[k] T) (t : T) :
    A t = b.coord 0 (A (b 0)) • t := by
  set c := b.coord 0 (A (b 0))
  have hA : A (b 0) = c • b 0 := eq_coord_smul_basis T b (A (b 0))
  calc A t = A (b.coord 0 t • b 0) := congrArg A (eq_coord_smul_basis T b t)
    _ = b.coord 0 t • (c • b 0) := by rw [map_smul, hA]
    _ = c • (b.coord 0 t • b 0) := smul_comm _ _ _
    _ = c • t := by rw [← eq_coord_smul_basis T b t]
end GroundTheory.ProfCoh
