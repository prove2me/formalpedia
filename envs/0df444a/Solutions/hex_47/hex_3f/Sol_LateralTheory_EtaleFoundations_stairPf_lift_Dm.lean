-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.stairPf.lift_Dm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:56.723459+00:00
-- url     : https://prove2.me/submissions/3780ae6d-2706-4636-9483-f11026984a0a

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
import Theorems.hex_83.hex_5b.Thm_LateralTheory_EtaleFoundations_stairPf_Dm_lof
import Theorems.hex_b1.hex_57.Thm_LateralTheory_EtaleFoundations_stairPf_lift_lof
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
theorem _root_.solution (τ : Pair C J T) (U : Scheme.{0}) (w : ℤ) (x : Tens C J U w) :
    τ.lift U (w + 1) (Dm U w (w + 1) rfl x) = Sec.map (T.d w (w + 1)) (τ.lift U w x) := by
  classical
  have : (τ.lift U (w + 1)) ∘ₗ Dm U w (w + 1) rfl = ((T.d w (w + 1)).hom.app (op U)).hom ∘ₗ τ.lift U w := by
    apply DirectSum.linearMap_ext; intro p; apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, Dm_lof, map_add, map_zsmul, TensorProduct.map_tmul, LinearMap.id_apply]
    erw [lift_lof, lift_lof, lift_lof]
    have := τ.leibniz U p.1.1 p.1.2 w p.2 a b
    simp only [Sec.map] at this
    rw [this, Units.smul_def]
  exact LinearMap.congr_fun this x
end LateralTheory.EtaleFoundations.stairPf
