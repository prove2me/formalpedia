-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.stairPf.lift_lof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:48.811986+00:00
-- url     : https://prove2.me/submissions/4dd5e31e-e65c-47c5-8e60-844f6ecd8377

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R]
variable {C J T : Cx R}
namespace LateralTheory.EtaleFoundations.stairPf
theorem _root_.solution (τ : Pair C J T) (U : Scheme.{0}) (w : ℤ) (p : Ix w) (a : Sec (C.X p.1.1) U)
    (b : Sec (J.X p.1.2) U) :
    τ.lift U w (DirectSum.lof (ULift.{1} R) (Ix w) (Cmp C J U w) p (a ⊗ₜ b)) = τ.mul U p.1.1 p.1.2 w p.2 a b := by
  classical
  unfold Pair.lift
  convert DirectSum.toModule_lof (ULift.{1} R) (M := Cmp C J U w) p (a ⊗ₜ[ULift.{1} R] b) using 1
  simp
end LateralTheory.EtaleFoundations.stairPf
