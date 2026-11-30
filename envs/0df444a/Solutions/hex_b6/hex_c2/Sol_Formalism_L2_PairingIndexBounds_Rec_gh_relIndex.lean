-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.gh_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:23:22.988511+00:00
-- url     : https://prove2.me/submissions/a1d12dbb-648e-41aa-b40e-cd35f0a615df

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_06.hex_76.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_rsmul
import Theorems.hex_75.hex_c3.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_toHalf
import Theorems.hex_9d.hex_ac.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_fromHalf
import Theorems.hex_4b.hex_7e.Thm_Formalism_L2_PairingIndexBounds_Rec_div_pow_mul_prod_pow_left
import Theorems.hex_59.hex_38.Thm_Formalism_L2_PairingIndexBounds_Rec_pow_mul_pow_mul_div_pow_eq
import Theorems.hex_b3.hex_1b.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_matI_add
import Theorems.hex_f1.hex_d3.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_matI_zero
import Theorems.hex_14.hex_59.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_hatY_coe
import Theorems.hex_1f.hex_00.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_lowB_inf
import Theorems.hex_53.hex_83.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_read_iff
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
variable [Fintype m] [Fintype n]
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (hC : ClosChar) (hA : ApproxLow) (v : HeightOneSpectrum R) (I : Ideal R)
    {γ t π πb x y : R} {e : ℕ} {u : K} (hu : u = (algebraMap R K πb / algebraMap R K π) ^ e)
    (hγ0 : γ ≠ 0) (hγI : γ ∈ I) (ht : t ∉ v.asIdeal) (hto : ∀ c ∈ I, ∃ o : R, t * c = γ * o)
    (hπ0 : π ≠ 0) (hπb : πb ∉ v.asIdeal) (hcop : ∀ s : R, s ∉ v.asIdeal → IsCoprime s π)
    (hxy : x * (πb ^ e * πb ^ e) + y * (π ^ e * π ^ e) = 1)
    (Y₀ Y₁ Y₂ : Submodule R (Matrix m n K)) {d₁ d₂ : R} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hl₁ : LowB d₁ (Y₁ : Set (Matrix m n K))) (hl₂ : LowB d₂ (Y₂ : Set (Matrix m n K)))
    (h01 : ∀ z ∈ Y₀, (π * πb) ^ e • z ∈ Y₁) (h10 : ∀ z ∈ Y₁, (π * πb) ^ e • z ∈ Y₀)
    (h02 : ∀ z ∈ Y₀, (π * πb) ^ e • z ∈ Y₂) :
    (I • Y₂ ⊓ I • sMod u Y₀).toAddSubgroup.relIndex (I • Y₁ ⊓ I • sMod u Y₀).toAddSubgroup =
      (hatY v Y₂).relIndex (hatY v Y₁) := by
  have hP : algebraMap R K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ0
  have hγ : algebraMap R K γ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hγ0
  have hcopB : ∀ s : R, s ∉ v.asIdeal → IsCoprime s (π ^ e * π ^ e) := fun s hs =>
    have h := (hcop s hs).pow_right (n := e); h.mul_right h
  have hB : ∀ Y : Submodule R (Matrix m n K), (∀ z ∈ Y₀, (π * πb) ^ e • z ∈ Y) →
      ∀ w ∈ I • sMod u Y₀, (π ^ e * π ^ e) • w ∈ I • Y := fun Y hY =>
    gh_fromHalf I hY (by rw [hu]; simp only [map_mul, map_pow]; exact pow_mul_pow_mul_div_pow_eq hP e)
  have hE : ∀ w ∈ I • Y₁, (x * (πb ^ e * πb ^ e)) • w ∈ I • sMod u Y₀ :=
    gh_toHalf I (r := x * (π * πb) ^ e) (fun z hz => by rw [mul_smul]; exact Y₀.smul_mem x (h10 z hz))
      (by rw [hu]; simp only [map_mul, map_pow]; exact div_pow_mul_prod_pow_left hP e)
  have hmem : ∀ w ∈ I • Y₁ ⊓ I • sMod u Y₀, matI v ((algebraMap R K γ)⁻¹ • w) ∈ hatY v Y₁ := fun w hw =>
    (gh_read_iff hC I v hγ0 hγI ht hto hcopB Y₁ hd₁ hl₁
      (hB Y₁ h01 w (Submodule.mem_inf.1 hw).2)).1 (Submodule.mem_inf.1 hw).1
  let φ : (I • Y₁ ⊓ I • sMod u Y₀).toAddSubgroup →+ hatY v Y₁ :=
    { toFun := fun w => ⟨matI v ((algebraMap R K γ)⁻¹ • (w : Matrix m n K)), hmem w w.2⟩
      map_zero' := by ext1; simp [gh_matI_zero]
      map_add' := fun w₁ w₂ => by ext1; simp [smul_add, gh_matI_add] }
  let ψ := (QuotientAddGroup.mk' ((hatY v Y₂).addSubgroupOf (hatY v Y₁))).comp φ
  have hker : ψ.ker = (I • Y₂ ⊓ I • sMod u Y₀).toAddSubgroup.addSubgroupOf
      (I • Y₁ ⊓ I • sMod u Y₀).toAddSubgroup := by
    ext w
    have hwA : (w : Matrix m n K) ∈ I • sMod u Y₀ := (Submodule.mem_inf.1 w.2).2
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
      Submodule.mem_inf, gh_read_iff hC I v hγ0 hγI ht hto hcopB Y₂ hd₂ hl₂ (hB Y₂ h02 w hwA)]
    exact ⟨fun h => ⟨h, hwA⟩, fun h => h.1⟩
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hz : (z : Matrix m n (v.adicCompletion K)) ∈ closure (matI v '' (Y₁ : Set (Matrix m n K))) := by
      rw [← gh_hatY_coe]; exact z.2
    obtain ⟨A, hA1, hAz⟩ := hA R K v m n Y₁ (Y₁ ⊓ Y₂) (d₁ * d₂) (mul_ne_zero hd₁ hd₂) (gh_lowB_inf hl₁ hl₂) _ hz
    have hγA : γ • A ∈ I • Y₁ := Submodule.smul_mem_smul hγI hA1
    have hw : (x * (πb ^ e * πb ^ e)) • (γ • A) ∈ I • Y₁ ⊓ I • sMod u Y₀ :=
      Submodule.mem_inf.2 ⟨Submodule.smul_mem _ _ hγA, hE _ hγA⟩
    refine ⟨⟨_, hw⟩, ?_⟩
    rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    show -(matI v ((algebraMap R K γ)⁻¹ • ((x * (πb ^ e * πb ^ e)) • (γ • A)))) +
      (z : Matrix m n (v.adicCompletion K)) ∈ hatY v Y₂
    have k1 : (algebraMap R K γ)⁻¹ • ((x * (πb ^ e * πb ^ e)) • (γ • A)) = (x * (πb ^ e * πb ^ e)) • A := by
      rw [gh_rsmul γ A, smul_comm (x * (πb ^ e * πb ^ e)) (algebraMap R K γ) A, smul_smul,
        inv_mul_cancel₀ hγ, one_smul]
    have hcf : (x * (πb ^ e * πb ^ e)) • A + (y * (π ^ e * π ^ e)) • A = A := by
      rw [← add_smul, hxy, one_smul]
    have hA' : matI v A = matI v ((x * (πb ^ e * πb ^ e)) • A) + matI v ((y * (π ^ e * π ^ e)) • A) := by
      rw [← gh_matI_add, hcf]
    have k2 : -(matI v ((x * (πb ^ e * πb ^ e)) • A)) + (z : Matrix m n (v.adicCompletion K)) =
        ((z : Matrix m n (v.adicCompletion K)) - matI v A) + matI v ((y * (π ^ e * π ^ e)) • A) := by
      rw [hA']; abel
    rw [k1, k2]
    refine add_mem ?_ ?_
    · rw [← SetLike.mem_coe, gh_hatY_coe]
      exact closure_mono (Set.image_mono (SetLike.coe_subset_coe.2 inf_le_right)) hAz
    · rw [← SetLike.mem_coe, gh_hatY_coe, hC R K v m n Y₂ d₂ hd₂ hl₂]
      refine ⟨πb ^ e * πb ^ e, fun h => (v.isPrime.mem_or_mem h).elim
        (fun h' => hπb (v.isPrime.mem_of_pow_mem _ h')) (fun h' => hπb (v.isPrime.mem_of_pow_mem _ h')), ?_⟩
      have : (πb ^ e * πb ^ e) • ((y * (π ^ e * π ^ e)) • A) = y • ((π * πb) ^ e • ((π * πb) ^ e • A)) := by
        simp only [smul_smul]
        congr 1
        ring
      rw [this]
      exact Y₂.smul_mem y (h02 _ (h10 A hA1))
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  exact Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)).toEquiv
end Formalism.L2.PairingIndexBounds.Rec
