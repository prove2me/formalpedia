-- Prove2me | solution 1 for GlobalTheory.LatBaseChange.nonempty_tensor_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:26.313481+00:00
-- url     : https://prove2.me/submissions/28dd5c2b-8abf-4aa6-b3c1-0e7bee4e0373

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtension
import Theorems.hex_ce.hex_ff.Thm_GlobalTheory_LatBaseChange_fx_eq_sum
import Theorems.hex_f2.hex_48.Thm_GlobalTheory_LatBaseChange_D_add
import Theorems.hex_81.hex_e4.Thm_GlobalTheory_LatBaseChange_D_eq
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct GlobalTheory.PerfdLat
open GlobalTheory GlobalTheory.LatBaseChange
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {f : A} {h : ℕ}
  {N : Submodule B (Fin h → B)} {L : Submodule A (Fin h → A)}
variable (hN : ∀ y : Fin h → B, algebraMap A B f • y ∈ N)
  (hL : ∀ x : Fin h → A, x ∈ L ↔ piMap (algebraMap A B) (Fin h) x ∈ N)
include hN hL
omit hN hL
namespace GlobalTheory.LatBaseChange
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (f : A) (h : ℕ)
    (N : Submodule B (Fin h → B)) (L : Submodule A (Fin h → A)), IsSMulRegular B (algebraMap A B f) →
    (∀ x : B, ∃ (a : A) (y : B), x = algebraMap A B a + algebraMap A B f * y) →
    (∀ (a : A) (y : B), algebraMap A B a = algebraMap A B f * y → ∃ b, a = f * b) →
    (∀ y : Fin h → B, algebraMap A B f • y ∈ N) →
    (∀ x : Fin h → A, x ∈ L ↔ piMap (algebraMap A B) (Fin h) x ∈ N) → Nonempty (TensorProduct A B L ≃ₗ[B] N) := by
  intro A B _ _ _ f h N L hreg hsurj hinj hN hL
  let μ : B ⊗[A] L →ₗ[B] (Fin h → B) := (incl B L).liftBaseChange B
  have hμ : ∀ (b : B) (x : L), μ (b ⊗ₜ x) = b • piMap (algebraMap A B) (Fin h) x := fun b x =>
    LinearMap.liftBaseChange_tmul _ _ _ _
  have hrange : ∀ t, μ t ∈ N := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => rw [hμ]; exact N.smul_mem b ((hL _).1 x.2)
    | add s t hs ht => rw [map_add]; exact N.add_mem hs ht
  have hμD : ∀ (a : L) (y : Fin h → B),
      μ (D hN hL a y) = piMap (algebraMap A B) (Fin h) a + algebraMap A B f • y := by
    intro a y
    simp only [D, map_add, map_sum, hμ, one_smul]
    congr 1
    ext k
    simp [fx, Finset.sum_apply, Pi.single_apply, mul_comm, Algebra.smul_def]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  have hdec : ∀ n : N, ∃ (a : L) (y : Fin h → B),
      (n : Fin h → B) = piMap (algebraMap A B) (Fin h) a + algebraMap A B f • y := by
    intro n
    choose a y hy using fun j => hsurj ((n : Fin h → B) j)
    have hn : (n : Fin h → B) = piMap (algebraMap A B) (Fin h) a + algebraMap A B f • y := funext fun j => by
      simp only [Pi.add_apply, piMap_apply, Pi.smul_apply, smul_eq_mul]
      exact hy j
    refine ⟨⟨a, (hL a).2 ?_⟩, y, hn⟩
    rw [eq_sub_of_add_eq hn.symm]
    exact N.sub_mem n.2 (hN y)
  choose ca cy hc using hdec
  let ψ : N → B ⊗[A] L := fun n => D hN hL (ca n) (cy n)
  have hψ : ∀ (n : N) (a : L) (y : Fin h → B),
      (n : Fin h → B) = piMap (algebraMap A B) (Fin h) a + algebraMap A B f • y → ψ n = D hN hL a y :=
    fun n a y hn => D_eq hN hL hreg hinj _ _ _ _ ((hc n).symm.trans hn)
  have hψadd : ∀ m n, ψ (m + n) = ψ m + ψ n := fun m n => by
    rw [hψ (m + n) (ca m + ca n) (cy m + cy n), D_add]
    rw [Submodule.coe_add, hc m, hc n, Submodule.coe_add, map_add, smul_add]
    abel
  let μN := LinearMap.codRestrict N μ hrange
  have hleft : ∀ t, ψ (μN t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, hψ 0 0 0 (by simp)]
      simp [D]
    | tmul b x =>
      obtain ⟨a0, c, rfl⟩ := hsurj b
      have he : ((μN ((algebraMap A B a0 + algebraMap A B f * c) ⊗ₜ x) : N) : Fin h → B) =
          piMap (algebraMap A B) (Fin h) (a0 • x : L) + algebraMap A B f • (c • piMap (algebraMap A B) (Fin h) x) := by
        change μ _ = _
        rw [hμ]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, piMap_apply, smul_eq_mul, Submodule.coe_smul, map_mul]
        ring
      rw [hψ _ _ _ he]
      have hfx : (f • x : L) = fx hN hL x := Subtype.ext rfl
      have h1 : (algebraMap A B a0) ⊗ₜ[A] x = (1 : B) ⊗ₜ (a0 • x) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_tmul]
      have h2 : (algebraMap A B f * c) ⊗ₜ[A] x =
          ∑ j, (c • piMap (algebraMap A B) (Fin h) x) j ⊗ₜ fx hN hL (Pi.single j 1) := by
        rw [← Algebra.smul_def, smul_tmul, hfx, fx_eq_sum, tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_tmul]
        congr 1
        simp [Algebra.smul_def, mul_comm]
      rw [add_tmul, h1, h2]
      rfl
    | add s t hs ht => rw [map_add, hψadd, hs, ht]
  refine ⟨LinearEquiv.ofBijective μN ⟨Function.LeftInverse.injective hleft, fun n => ?_⟩⟩
  exact ⟨D hN hL (ca n) (cy n), Subtype.ext ((hμD _ _).trans (hc n).symm)⟩
end GlobalTheory.LatBaseChange
