-- Prove2me | solution 1 for GlobalTheory.KeyOriginCut.torsor_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:36:39.848284+00:00
-- url     : https://prove2.me/submissions/fdd545ea-3c5d-4c6e-ac1a-b23d21e5fb43

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_3a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadTorsorToEtaleAlgebraStatement
import Definitions.hex_f3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictHenselisationPrimeEq
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_GenFibLift_den_coe
import Theorems.hex_aa.hex_bd.Thm_GlobalTheory_LocAcyc_zmodTensorAct_tmul
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_TorsorColim_prodMapOf_tmul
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
attribute [local simp] GlobalTheory.GenFibLift.den_coe
attribute [local simp] GlobalTheory.LocAcyc.zmodTensorAct_tmul
attribute [local simp] GlobalTheory.TorsorColim.bcAct_tmul
attribute [local simp] GlobalTheory.TorsorColim.prodMapOf_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.KeyOriginCut
namespace GlobalTheory.KeyOriginCut
theorem _root_.solution : ∀ (B₁ B₂ D₁ : Type) [CommRing B₁] [CommRing B₂] [CommRing D₁] [Algebra B₁ B₂] [Algebra B₁ D₁]
    (q : ℕ), 0 < q → ∀ (act₁ : Multiplicative (ZMod q) →* (D₁ ≃ₐ[B₁] D₁)),
    GlobalTheory.KeyOriginCut.IsZTorsor B₁ D₁ q act₁ →
    ∃ act₂ : Multiplicative (ZMod q) →* (TensorProduct B₁ B₂ D₁ ≃ₐ[B₂] TensorProduct B₁ B₂ D₁),
      GlobalTheory.KeyOriginCut.IsZTorsor B₂ (TensorProduct B₁ B₂ D₁) q act₂ := by
  intro B₁ B₂ D₁ _ _ _ _ _ q hq act₁ h
  haveI : NeZero q := ⟨hq.ne'⟩
  classical
  obtain ⟨hfin, hproj, hff, hbij⟩ := h
  let act₂ : Multiplicative (ZMod q) →* (B₂ ⊗[B₁] D₁ ≃ₐ[B₂] B₂ ⊗[B₁] D₁) :=
    { toFun := fun g => Algebra.TensorProduct.congr AlgEquiv.refl (act₁ g)
      map_one' := by
        refine AlgEquiv.ext fun x => ?_
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b d => simp [Algebra.TensorProduct.congr_apply]
        | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
      map_mul' := by
        intro g h
        refine AlgEquiv.ext fun x => ?_
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b d => simp [Algebra.TensorProduct.congr_apply]
        | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy] }
  refine ⟨act₂, inferInstance, inferInstance, inferInstance, ?_⟩
  let e₀ := LinearEquiv.ofBijective (Algebra.TensorProduct.productMap
      (Pi.algHom B₁ (fun _ : Multiplicative (ZMod q) => D₁) (fun _ => AlgHom.id B₁ D₁))
      (Pi.algHom B₁ (fun _ : Multiplicative (ZMod q) => D₁) (fun g => (act₁ g).toAlgHom))).toLinearMap hbij
  have key : ∀ z : B₂ ⊗[B₁] (D₁ ⊗[B₁] D₁),
      Algebra.TensorProduct.productMap
        (Pi.algHom B₂ (fun _ : Multiplicative (ZMod q) => B₂ ⊗[B₁] D₁) (fun _ => AlgHom.id B₂ _))
        (Pi.algHom B₂ (fun _ : Multiplicative (ZMod q) => B₂ ⊗[B₁] D₁) (fun g => (act₂ g).toAlgHom))
        (TensorProduct.AlgebraTensorModule.distribBaseChange B₁ B₂ D₁ D₁ z) =
      TensorProduct.piRight B₁ B₂ B₂ (fun _ : Multiplicative (ZMod q) => D₁)
        (LinearEquiv.baseChange B₁ B₂ _ _ e₀ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul b w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
      | tmul x y =>
        funext g
        simp [act₂, e₀, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          Algebra.TensorProduct.productMap_apply_tmul, TensorProduct.piRight_apply,
          Algebra.TensorProduct.congr_apply]
        congr 1
  have hfun : ⇑(Algebra.TensorProduct.productMap
        (Pi.algHom B₂ (fun _ : Multiplicative (ZMod q) => B₂ ⊗[B₁] D₁) (fun _ => AlgHom.id B₂ _))
        (Pi.algHom B₂ (fun _ : Multiplicative (ZMod q) => B₂ ⊗[B₁] D₁) (fun g => (act₂ g).toAlgHom))) =
      ⇑(TensorProduct.piRight B₁ B₂ B₂ (fun _ : Multiplicative (ZMod q) => D₁)) ∘
        ⇑(LinearEquiv.baseChange B₁ B₂ _ _ e₀) ∘
        ⇑(TensorProduct.AlgebraTensorModule.distribBaseChange B₁ B₂ D₁ D₁).symm := by
    funext z
    simp only [Function.comp_apply]
    rw [← key, LinearEquiv.apply_symm_apply]
  rw [hfun]
  exact (TensorProduct.piRight B₁ B₂ B₂ _).bijective.comp
    ((LinearEquiv.baseChange B₁ B₂ _ _ e₀).bijective.comp
      (TensorProduct.AlgebraTensorModule.distribBaseChange B₁ B₂ D₁ D₁).symm.bijective)
end GlobalTheory.KeyOriginCut
