-- Prove2me | solution 1 for LateralTheory.E.LeafPolyEtPf.LeafPolyEt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:20.59034+00:00
-- url     : https://prove2.me/submissions/e1b94d80-fad7-4ad8-9521-d9e30cae4077

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Definitions.hex_b6.hex_27.Def_Development_EtaleCohomology_EtaleSheaves_LeafPolyEtPf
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
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafPolyEtPf
namespace LateralTheory.E.LeafPolyEtPf
theorem _root_.solution : LateralTheory.E.LeafRoofEtPPf.LeafPolyEt := by
  intro d C B D _ _ _ _ φ hφ
  letI : Algebra C B := (φ.comp MvPolynomial.C).toAlgebra
  let P := MvPolynomial (Fin d) C
  letI : Algebra P B := φ.toAlgebra
  haveI : IsScalarTower C P B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale P B := by rw [← RingHom.etale_algebraMap]; exact hφ
  let e2 : MvPolynomial (Fin d) D ≃+* P ⊗[C] D :=
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) C D).symm.toRingEquiv.trans (Algebra.TensorProduct.comm C D P).toRingEquiv
  let e1 : (P ⊗[C] D) ⊗[P] B ≃ₐ[P] B ⊗[C] D :=
    (Algebra.TensorProduct.comm P (P ⊗[C] D) B).trans (Algebra.TensorProduct.cancelBaseChange C P P B D)
  have hg : (algebraMap (P ⊗[C] D) ((P ⊗[C] D) ⊗[P] B)).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  have key : MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : D →ₐ[C] B ⊗[C] D).toRingHom
      (fun j => φ (MvPolynomial.X j) ⊗ₜ[C] (1:D)) =
      (e1.toRingEquiv.toRingHom.comp (algebraMap (P ⊗[C] D) ((P ⊗[C] D) ⊗[P] B))).comp
        e2.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [e1, e2, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.coe_trans, AlgEquiv.coe_ringEquiv]
      rw [show (MvPolynomial.C r : MvPolynomial (Fin d) D) = MvPolynomial.monomial 0 r from rfl,
        MvPolynomial.algebraTensorAlgEquiv_symm_monomial]
      simp only [MvPolynomial.monomial_zero', MvPolynomial.C_1]
      show _ = (Algebra.TensorProduct.cancelBaseChange C P P B D)
        ((Algebra.TensorProduct.comm P (P ⊗[C] D) B) (((1 : P) ⊗ₜ[C] r) ⊗ₜ[P] (1 : B)))
      simp
    · intro j
      simp [e1, e2]
      rw [Algebra.smul_def, mul_one]; rfl
  rw [key]
  have hc := RingHom.Etale.stableUnderComposition
  exact hc _ _ (RingHom.Etale.of_bijective e2.bijective) (hc _ _ hg (RingHom.Etale.of_bijective e1.bijective))
end LateralTheory.E.LeafPolyEtPf
