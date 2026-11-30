-- Prove2me | solution 1 for GlobalTheory.EtC.TensQis.tDecomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:05:18.585035+00:00
-- url     : https://prove2.me/submissions/4e35526d-bbfc-43b7-890d-02461f8062e1

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplexStatement
import Definitions.hex_2f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIso
import Theorems.hex_78.hex_d5.Thm_GlobalTheory_EtC_TensQis_lof_shift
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensQis
open scoped DirectSum TensorProduct
variable {R : Type} [CommRing R] {I I' J T T' : Cx R}
namespace GlobalTheory.EtC.TensQis
theorem _root_.solution (f : I ⟶ I') (U : Scheme.{0}) (w : ℤ) (x : Tens (mappingCone f) J U w) :
    tInl f U w (tFst f U w x) + tInr f U w (tSnd f U w x) = x := by
  have : (tInl f U w ∘ₗ tFst f U w + tInr f U w ∘ₗ tSnd f U w :
      Tens (mappingCone f) J U w →ₗ[ULift.{1} R] Tens (mappingCone f) J U w) = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun p => TensorProduct.ext' fun a b => ?_
    obtain ⟨⟨s, t⟩, hp⟩ := p
    simp only [LinearMap.add_apply, LinearMap.comp_apply, tInl, tInr, tFst, tSnd, DirectSum.toModule_lof,
      TensorProduct.map_tmul, LinearMap.id_apply]
    change DirectSum.lof (ULift.{1} R) {p : ℤ × ℤ // p.1 + p.2 = w}
        (fun q => Sec ((mappingCone f).X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) ⟨(s + 1 - 1, t), by omega⟩
        (Sec.map ((mappingCone.inl f).v (s + 1) (s + 1 - 1) (by omega)) (Sec.map ((mappingCone.fst f).1.v s (s + 1) rfl) a) ⊗ₜ b) +
      DirectSum.lof (ULift.{1} R) {p : ℤ × ℤ // p.1 + p.2 = w}
        (fun q => Sec ((mappingCone f).X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) ⟨(s, t), hp⟩
        (Sec.map ((mappingCone.inr f).f s) (Sec.map ((mappingCone.snd f).v s s (add_zero s)) a) ⊗ₜ b) =
      DirectSum.lof (ULift.{1} R) {p : ℤ × ℤ // p.1 + p.2 = w}
        (fun q => Sec ((mappingCone f).X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) ⟨(s, t), hp⟩ (a ⊗ₜ b)
    rw [lof_shift f U w s t hp _ (by omega), ← map_add, ← TensorProduct.add_tmul, ← cone_eta]
  exact congrArg (fun k => k x) this
end GlobalTheory.EtC.TensQis
