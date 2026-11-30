-- Prove2me | solution 1 for LateralTheory.E.LeafJacobianPf.mapBaseChange_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:48.345035+00:00
-- url     : https://prove2.me/submissions/c634253e-2610-4282-b323-d2f1ff8b9b41

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_c9.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafJacobianPf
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
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafJacobianPf
namespace LateralTheory.E.LeafJacobianPf
theorem _root_.solution (A ι S : Type) [CommRing A] [CommRing S] [Algebra A S]
    [Algebra (MvPolynomial ι A) S] [IsScalarTower A (MvPolynomial ι A) S]
    (hli : LinearIndependent S fun i => KaehlerDifferential.D A S (algebraMap (MvPolynomial ι A) S (X i)))
    (hsp : Submodule.span S (Set.range fun i => KaehlerDifferential.D A S (algebraMap (MvPolynomial ι A) S (X i))) = ⊤) :
    Function.Bijective (KaehlerDifferential.mapBaseChange A (MvPolynomial ι A) S) := by
  let bT := Algebra.TensorProduct.basis S (KaehlerDifferential.mvPolynomialBasis A ι)
  let bS := Module.Basis.mk hli hsp.ge
  have h : KaehlerDifferential.mapBaseChange A (MvPolynomial ι A) S = (bT.equiv bS (Equiv.refl ι)).toLinearMap := by
    refine bT.ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]
    simp [bT, Algebra.TensorProduct.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.mapBaseChange_tmul]
  rw [h]
  exact (bT.equiv bS (Equiv.refl ι)).bijective
end LateralTheory.E.LeafJacobianPf
