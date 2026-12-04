-- Prove2me | solution 1 for GroundTheory.ProfCoh.dualityMap_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:54:10.997496+00:00
-- url     : https://prove2.me/submissions/7b52bb4b-3de2-4a6f-8107-0340b6252b7d

import Mathlib
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Theorems.hex_d7.hex_1f.Thm_GroundTheory_ProfCoh_cupPairing_toDualDual
import Theorems.hex_52.hex_a0.Thm_GroundTheory_ProfCoh_dualityMap_apply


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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TotallyDisconnectedSpace Γ] {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) Γ} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n}
omit [NeZero n]
namespace GroundTheory.ProfCoh
theorem _root_.solution (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M]
    [IsDiscreteRep (dualRep D (dualRep D M))] (x : cohomology M 2)
    (y : cohomology (dualRep D M) 0) :
    dualityMap D (rfl : 2 + 0 = 2) t M x y =
      dualityMap D (rfl : 0 + 2 = 2) t (dualRep D M) y
        ((cohomologyMap (toDualDual D M) 2).hom x) := by
  rw [dualityMap_apply, dualityMap_apply, cupPairing_toDualDual]
end GroundTheory.ProfCoh
