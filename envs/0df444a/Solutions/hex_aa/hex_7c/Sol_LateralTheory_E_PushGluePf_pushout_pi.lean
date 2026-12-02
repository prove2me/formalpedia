-- Prove2me | solution 1 for LateralTheory.E.PushGluePf.pushout_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:16:36.533918+00:00
-- url     : https://prove2.me/submissions/39575fba-08da-438a-b174-7be0332e9200

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_c5.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_PushGluePf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.PushGluePf
namespace LateralTheory.E.PushGluePf
theorem _root_.solution {D Y' : CommRingCat.{0}} (φ' : D ⟶ Y') {ι : Type} [Fintype ι] (D₁ : ι → CommRingCat.{0})
    (e : ∀ k, D ⟶ D₁ k) (Y₁ : ι → CommRingCat.{0}) (u : ∀ k, Y' ⟶ Y₁ k) (φ₁ : ∀ k, D₁ k ⟶ Y₁ k)
    (hpo : ∀ k, IsPushout φ' (e k) (u k) (φ₁ k)) :
    IsPushout φ' (piMap D₁ e) (CommRingCat.ofHom (Pi.ringHom fun k => (u k).hom))
      (CommRingCat.ofHom (Pi.ringHom fun k => (φ₁ k).hom.comp (Pi.evalRingHom (fun k => D₁ k) k))) := by
  classical
  letI : Algebra D Y' := φ'.hom.toAlgebra
  letI : ∀ k, Algebra D (D₁ k) := fun k => (e k).hom.toAlgebra
  have hT : IsPushout φ' (piMap D₁ e) _ _ := CommRingCat.isPushout_tensorProduct D Y' (∀ k, D₁ k)
  have hTk : ∀ k, IsPushout φ' (e k) _ _ := fun k => CommRingCat.isPushout_tensorProduct D Y' (D₁ k)
  let isk : ∀ k, CommRingCat.of (Y' ⊗[D] D₁ k) ≅ Y₁ k := fun k => IsPushout.isoIsPushout _ _ (hTk k) (hpo k)
  have hl : ∀ k (y : Y'), (isk k).hom (y ⊗ₜ 1) = u k y := fun k y => by
    have := IsPushout.inl_isoIsPushout_hom _ _ (hTk k) (hpo k)
    exact congrArg (fun f => f.hom y) this
  have hr : ∀ k (d : D₁ k), (isk k).hom (1 ⊗ₜ d) = φ₁ k d := fun k d => by
    have := IsPushout.inr_isoIsPushout_hom _ _ (hTk k) (hpo k)
    exact congrArg (fun f => f.hom d) this
  let e₄ : CommRingCat.of (Y' ⊗[D] (∀ k, D₁ k)) ≅ CommRingCat.of (∀ k, Y₁ k) :=
    ((Algebra.TensorProduct.piRight D D Y' (fun k => D₁ k)).toRingEquiv.trans
      (RingEquiv.piCongrRight fun k => (isk k).commRingCatIsoToRingEquiv)).toCommRingCatIso
  refine hT.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e₄ (by simp) (by simp) ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun y => funext fun k => ?_)
    have h4 : e₄.hom (y ⊗ₜ (1 : ∀ k, D₁ k)) k = (isk k).hom (y ⊗ₜ 1) := by
      simp [e₄, Algebra.TensorProduct.piRight_tmul]; rfl
    exact h4.trans (hl k y)
  · refine CommRingCat.hom_ext (RingHom.ext fun d => funext fun k => ?_)
    have h4 : e₄.hom ((1 : Y') ⊗ₜ d) k = (isk k).hom (1 ⊗ₜ d k) := by
      simp [e₄, Algebra.TensorProduct.piRight_tmul]; rfl
    exact h4.trans (hr k (d k))
end LateralTheory.E.PushGluePf
