-- Prove2me | solution 1 for GlobalTheory.BKReal.OfCrystal.exists_basis_of_dual_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:15:36.184188+00:00
-- url     : https://prove2.me/submissions/6b40ae5b-2eb8-4f55-91e0-66122cc3d07c

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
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
theorem _root_.solution {A R V I : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype I]
    (g : A → R) (ε : I → R) (h1 : ∀ τ, ε τ * ε τ = ε τ) (h2 : ∀ τ σ, τ ≠ σ → ε τ * ε σ = 0)
    (h3 : ∑ τ, ε τ = 1) (hch : ∀ τ (m m' : ℕ), m • ε τ = m' • ε τ → m = m') {n : ℕ}
    (v : Module.Basis (Fin n) R V) (N : AddSubgroup V) (hεN : ∀ τ, ∀ x ∈ N, ε τ • x ∈ N)
    (h : ∀ τ, ∃ (m : ℕ) (b : Fin m → V) (μ : Fin m → V →ₗ[R] R), (∀ k, b k ∈ N) ∧
      (∀ j k, μ j (b k) = if j = k then ε τ else 0) ∧ (∀ x, ∑ j, μ j x • b j = ε τ • x) ∧
      ∀ x ∈ N, ∀ j, ∃ f, μ j x = ε τ * g f) :
    ∃ b : Module.Basis (Fin n) R V, (∀ k, b k ∈ N) ∧
      ∀ x ∈ N, ∀ j, ∃ f : I → A, b.repr x j = ∑ τ, ε τ * g (f τ) := by
  classical
  have h' : ∀ τ, ∃ (b : Fin n → V) (μ : Fin n → V →ₗ[R] R), (∀ k, b k ∈ N) ∧
      (∀ j k, μ j (b k) = if j = k then ε τ else 0) ∧ (∀ x, ∑ j, μ j x • b j = ε τ • x) ∧
      ∀ x ∈ N, ∀ j, ∃ f, μ j x = ε τ * g f := fun τ => by
    obtain ⟨m, b, μ, hb, hd, hs, hf⟩ := h τ
    obtain rfl : m = n := by
      refine hch τ _ _ ?_
      have e1 : ∑ j, μ j (b j) = m • ε τ := by simp [hd]
      have e2 : ∑ i, v.repr (∑ j, μ j (v i) • b j) i = n • ε τ := by simp [hs]
      rw [← e1, ← e2]
      simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← v.sum_repr (b j)]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    exact ⟨b, μ, hb, hd, hs, hf⟩
  choose b μ hb hd hs hf using h'
  have key : ∀ {Y : Type} [AddCommGroup Y] [Module R Y] (y : I → Y) (τ : I),
      ε τ • ∑ σ, ε σ • y σ = ε τ • y τ := fun y τ => by
    rw [Finset.smul_sum, Finset.sum_eq_single τ (fun σ _ hσ => by
      rw [smul_smul, h2 _ _ hσ.symm, zero_smul]) (by simp), smul_smul, h1]
  let B : Fin n → V := fun k => ∑ τ, ε τ • b τ k
  let F : V →ₗ[R] (Fin n → R) := LinearMap.pi fun j => ∑ τ, ε τ • μ τ j
  have hF : ∀ x j, F x j = ∑ τ, ε τ • μ τ j x := fun x j => by simp [F]
  have hFB : ∀ k j, F (B k) j = if j = k then 1 else 0 := fun k j => by
    rw [hF]
    simp only [← map_smul, B, key]
    simp only [map_smul, hd, smul_eq_mul, mul_ite, h1, mul_zero]
    split_ifs
    · exact h3
    · simp
  have hBF : ∀ x, ∑ j, F x j • B j = x := fun x => by
    simp only [hF, Finset.sum_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [← one_smul R x, ← h3, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [show ε τ • x = ε τ • ε τ • x by rw [smul_smul, h1], ← hs τ x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, mul_smul, key, smul_comm]
  let G : V ≃ₗ[R] (Fin n → R) := LinearEquiv.ofLinear F (Fintype.linearCombination R B)
    ((Pi.basisFun R (Fin n)).ext fun k => funext fun j => by
      simp [hFB, Pi.single_apply])
    (LinearMap.ext fun x => by simpa [Fintype.linearCombination_apply] using hBF x)
  refine ⟨Module.Basis.ofEquivFun G, fun k => ?_, fun x hx j => ?_⟩
  · have : Module.Basis.ofEquivFun G k = B k := by
      simp [G]
    rw [this]
    exact sum_mem fun τ _ => hεN τ _ (hb τ k)
  · choose f hf using fun τ => hf τ x hx j
    refine ⟨f, ?_⟩
    rw [Module.Basis.ofEquivFun_repr_apply]
    change F x j = _
    simp only [hF, hf, smul_eq_mul, ← mul_assoc, h1]
end GlobalTheory.BKReal.OfCrystal
