-- Prove2me | solution 1 for GlobalTheory.BKReal.OfCrystal.exists_dual_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:18.195019+00:00
-- url     : https://prove2.me/submissions/58416c6d-9f65-4c35-b7d0-749ef9089aba

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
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
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal
namespace GlobalTheory.BKReal.OfCrystal
theorem _root_.solution {A S W R V ι : Type} [CommRing A] [CommRing S] [CommRing W] [CommRing R]
    [AddCommGroup V] [Module R V] [Module W V] [Module A V] [Fintype ι] (ω : W →+* R) (g : A →+* R)
    (hW : ∀ (w : W) (v : V), w • v = ω w • v) (hA : ∀ (f : A) (v : V), f • v = g f • v) (ψ : S →+* W)
    (c : Module.Basis ι W V) (ε : R) (hε : ε * ε = ε) (N : AddSubgroup V)
    (hN : ∀ x, x ∈ N ↔ ∃ s : ι → S, x = ∑ i, ψ (s i) • c i) (hεN : ∀ x ∈ N, ε • x ∈ N)
    (hψ : ∀ s, ∃ f, ε * ω (ψ s) = ε * g f)
    (hgen : ∀ p : R → Prop, p 0 → (∀ w f, p (ω w * g f)) → (∀ r r', p r → p r' → p (r + r')) → ∀ r, p r)
    (hg : ∀ f, ∀ x ∈ N, g f • x ∈ N)
    (M : Submodule A V) (hM : ∀ x, x ∈ M ↔ x ∈ N ∧ ε • x = x) {m : ℕ} (β : Module.Basis (Fin m) A M) :
    ∃ (b : Fin m → V) (μ : Fin m → V →ₗ[R] R), (∀ k, b k ∈ N) ∧
      (∀ j k, μ j (b k) = if j = k then ε else 0) ∧ (∀ x, ∑ j, μ j x • b j = ε • x) ∧
      ∀ x ∈ N, ∀ j, ∃ f, μ j x = ε * g f := by
  classical
  letI : Algebra W R := ω.toAlgebra
  have hm : ∀ x ∈ N, ε • x ∈ M := fun x hx => (hM _).2 ⟨hεN x hx, by rw [smul_smul, hε]⟩
  have hc : ∀ i, c i ∈ N := fun i => (hN _).2 ⟨Pi.single i 1, by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp⟩
  let ν : Fin m → V →ₗ[W] R := fun j => c.constr W fun i => ε * g (β.repr ⟨_, hm _ (hc i)⟩ j)
  have hν : ∀ j x (hx : x ∈ N), ν j x = ε * g (β.repr ⟨_, hm x hx⟩ j) := fun j x hx => by
    obtain ⟨s, hs⟩ := (hN x).1 hx
    choose f hf using fun i => hψ (s i)
    have h1 : (⟨_, hm x hx⟩ : M) = ∑ i, f i • (⟨_, hm _ (hc i)⟩ : M) := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      change ε • x = _
      rw [hs, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = f i • ε • c i
      rw [hW, hA, smul_smul, smul_smul, hf, mul_comm])
    rw [h1, hs, map_sum, map_sum, Finset.sum_apply', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, ← mul_assoc, ← hf]
    simp only [ν, Module.Basis.constr_basis]
    change ω _ * _ = _
    ring
  have hνW : ∀ j w x, ν j (ω w • x) = ω w * ν j x := fun j w x => by rw [← hW, map_smul]; rfl
  have hνA : ∀ j f x, ν j (g f • x) = g f * ν j x := fun j f x => by
    rw [← c.sum_repr x, Finset.smul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hW, smul_comm, hνW, hνW, hν _ _ (hg f _ (hc i)), hν _ _ (hc i)]
    have h1 : (⟨_, hm _ (hg f _ (hc i))⟩ : M) = f • (⟨_, hm _ (hc i)⟩ : M) := Subtype.ext (by
      change ε • g f • c i = f • ε • c i
      rw [hA, smul_comm])
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
    ring
  let μ : Fin m → V →ₗ[R] R := fun j =>
    { toFun := ν j
      map_add' := map_add _
      map_smul' := fun r x => by
        refine hgen (fun r => ν j (r • x) = r * ν j x) (by simp) (fun w f => ?_) (fun r r' h h' => ?_) r
        · simp only [mul_smul, hνW, hνA, mul_assoc]
        · simp only [add_smul, map_add, add_mul, h, h'] }
  have hμ : ∀ j x, μ j x = ν j x := fun _ _ => rfl
  refine ⟨fun k => β k, μ, fun k => ((hM _).1 (β k).2).1, fun j k => ?_, fun x => ?_,
    fun x hx j => ⟨_, hν j x hx⟩⟩
  · rw [hμ, hν _ _ ((hM _).1 (β k).2).1]
    have h1 : (⟨_, hm _ ((hM _).1 (β k).2).1⟩ : M) = β k := Subtype.ext ((hM _).1 (β k).2).2
    rw [h1, β.repr_self, Finsupp.single_apply]
    by_cases h : j = k
    · simp [h]
    · simp [h, Ne.symm h]
  · have h0 : ∀ i, ∑ j, μ j (c i) • (β j : V) = ε • c i := fun i => by
      have h1 := congrArg (fun y : M => ε • (y : V)) (β.sum_repr ⟨_, hm _ (hc i)⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.smul_sum, smul_smul, hε] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hμ, hν _ _ (hc i), mul_smul, ← hA]
      rfl
    rw [← c.sum_repr x]
    simp only [hW, map_sum, map_smul, Finset.sum_smul, Finset.smul_sum, smul_eq_mul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum, h0, smul_comm]
end GlobalTheory.BKReal.OfCrystal
