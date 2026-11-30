-- Prove2me | solution 1 for GlobalTheory.EtC.Tens.d_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:33.127335+00:00
-- url     : https://prove2.me/submissions/e1b317cc-5186-4419-9f3d-666ae84dc1ca

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_f9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatEtaleSheafPreservesLocalExactnessStatement
import Definitions.hex_68.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplex
import Theorems.hex_33.hex_89.Thm_GlobalTheory_EtC_Tens_d_of_tmul
import Theorems.hex_b7.hex_38.Thm_GlobalTheory_EtC_Sec_map_d_d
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
open scoped DirectSum TensorProduct
namespace GlobalTheory.EtC
namespace Tens
theorem _root_.solution (I J : Cx R) (U : Scheme.{0}) (w : ℤ) (x : Tens I J U w) :
    Tens.d I J U (w + 1) (Tens.d I J U w x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of p y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have e := Tens.d_of_tmul I J U w p a b
      have e1 := Tens.d_of_tmul I J U (w + 1) ⟨(p.1.1 + 1, p.1.2), by have := p.2; simp only at this ⊢; omega⟩
        (Sec.map (I.d p.1.1 (p.1.1 + 1)) a) b
      have e2 := Tens.d_of_tmul I J U (w + 1) ⟨(p.1.1, p.1.2 + 1), by have := p.2; simp only at this ⊢; omega⟩
        a (Sec.map (J.d p.1.2 (p.1.2 + 1)) b)
      simp only [Tens.of, DirectSum.lof_eq_of] at e e1 e2
      rw [e, map_add, map_zsmul, e1, e2]
      simp only [Sec.map_d_d, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, zero_add, smul_zero, add_zero,
        smul_add, Int.negOnePow_succ, Units.val_neg, neg_smul, smul_smul]
      simp
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
end Tens
end GlobalTheory.EtC
