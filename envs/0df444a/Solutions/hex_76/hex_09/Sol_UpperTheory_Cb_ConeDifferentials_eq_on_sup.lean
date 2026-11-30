-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.eq_on_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:40.297629+00:00
-- url     : https://prove2.me/submissions/5abe0045-0345-4afe-99fa-ba0678e135fd

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {R : Type} [CommRing R]
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {E : Spc} {n : ℕ} {T : Scheme.{0}ᵒᵖ} {M : Type*} [AddCommGroup M] [Module (ULift.{1} R) M]
    (A B : (((chainsP R).obj E).X n).obj T →ₗ[ULift.{1} R] M) {G : Set (Sx E n T)}
    (h : ∀ s ∈ G, A (gen E n T s) = B (gen E n T s)) (z : (((chainsP R).obj E).X n).obj T)
    (hz : Sup E n T z G) : A z = B z := by
  let w : ULift (Sx E n T) →₀ ULift.{1} R := z
  have hw : z = ∑ u ∈ w.support, w u • gen E n T u.down := by
    change w = _
    conv_lhs => rw [← Finsupp.sum_single w]
    simp only [Finsupp.sum, gen]
    refine Finset.sum_congr rfl fun u _ => ?_
    change Finsupp.single u (w u) = w u • Finsupp.single u (1 : ULift.{1} R)
    rw [Finsupp.smul_single_one]
  rw [hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_smul, map_smul, h _ (hz u (Finsupp.mem_support_iff.mp hu))]
end UpperTheory.Cb.ConeDifferentials
