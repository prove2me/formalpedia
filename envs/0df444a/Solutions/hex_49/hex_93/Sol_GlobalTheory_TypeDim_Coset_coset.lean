-- Prove2me | solution 1 for GlobalTheory.TypeDim.Coset.coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:27:18.363957+00:00
-- url     : https://prove2.me/submissions/42fe2772-ef5e-4cce-bdb7-a6ae22fa2d83

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
import Definitions.hex_28.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriMemParab
import Theorems.hex_84.hex_f4.Thm_GlobalTheory_TypeDim_Coset_perm_normal
import Theorems.hex_30.hex_ad.Thm_GlobalTheory_TypeDim_Coset_permGL_mem_parab
import Theorems.hex_9b.hex_e0.Thm_GlobalTheory_TypeDim_Coset_exists_lift
import Theorems.hex_74.hex_01.Thm_GlobalTheory_TypeDim_Coset_incl_permO
import Theorems.hex_a1.hex_57.Thm_GlobalTheory_TypeDim_Coset_red_permO
import Theorems.hex_ff.hex_92.Thm_GlobalTheory_TypeDim_Coset_exists_blocks
import Theorems.hex_16.hex_fe.Thm_GlobalTheory_TypeDim_Coset_hasBlocks_split
import Theorems.hex_81.hex_9c.Thm_GlobalTheory_TypeDim_Coset_blockTri_mem_parab
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_90.hex_a7.Thm_Formalism_L2_DIV_mem_blockTri
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_47.hex_e4.Thm_GlobalTheory_FinGL_Bruhat_exists_perm_rep_blockTri
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_07.hex_9b.Thm_GlobalTheory_SplitWeil_iwasawa_blockTriangular
import Theorems.hex_87.hex_f9.Thm_GlobalTheory_TypeDim_incl_diagO_one
import Theorems.hex_75.hex_52.Thm_GlobalTheory_TypeDim_incl_val
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.TypeDim.Coset
private theorem blockIndex_true_eq_natAdd (r t : ℕ) (i : Fin t) :
    part r t ⟨true, i⟩ = Fin.natAdd r i := Fin.ext (by simp [part])
private theorem blockIndex_false_eq_castAdd (r t : ℕ) (i : Fin r) :
    part r t ⟨false, i⟩ = Fin.castAdd t i := Fin.ext (by simp [part])
private theorem mem_parab_iff_lower_left_eq_zero {R : Type} [CommRing R] {r t : ℕ} {g : GL (Fin (r + t)) R} :
    g ∈ parab R (part r t) ↔ ∀ (i : Fin t) (j : Fin r), g.val (Fin.natAdd r i) (Fin.castAdd t j) = 0 := by
  rw [mem_parab_iff]
  constructor
  · intro h i j
    have := h true false i j (by decide)
    rwa [blockIndex_true_eq_natAdd, blockIndex_false_eq_castAdd] at this
  · intro h a b i j hab
    cases a <;> cases b
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · rw [blockIndex_true_eq_natAdd, blockIndex_false_eq_castAdd]
      exact h i j
    · exact absurd hab (by decide)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.TypeDim.Coset
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.Coset
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.TypeDim.Coset
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (g : GL (Fin (r + t)) k), ∃ (p : parab k (part r t)) (w : Equiv.Perm (Fin (r + t))) (S : Finset (Fin r)) (a a₁ : GL (Fin r) 𝒪[k]) (h : GL (Fin (r + t)) 𝒪[k]) (d : GL (Fin t) 𝒪[k]), Nice r t w S ∧ red k r a₁ = 1 ∧ HasBlocks h a₁ d ∧ g = p * (GlobalTheory.Parabolic.permGL k w * diagOne k r t a * incl k (r + t) h) := by
  intro k _ _ _ _ r t g
  classical

  obtain ⟨b, hb, w', hw', hg⟩ := GlobalTheory.SplitWeil.iwasawa_blockTriangular k (Fin (r + t))
    (fun i : Fin (r + t) => if (i : ℕ) < r then 0 else 1) g
  obtain ⟨κ, hκ⟩ := hw'
  have hκ' : incl k (r + t) κ = w' := hκ
  have hbP : b ∈ parab k (part r t) :=
    blockTri_mem_parab (Formalism.L2.DIV.mem_blockTri.mpr fun i j hij => hb hij)

  have hmono : Monotone (fun i : Fin (r + t) => if (i : ℕ) < r then 0 else 1) := by
    intro x y hxy
    have : (x : ℕ) ≤ y := hxy
    dsimp only
    split_ifs <;> omega
  obtain ⟨w₀, p', p, hbr⟩ := GlobalTheory.FinGL.Bruhat.exists_perm_rep_blockTri 𝓀[k] (r + t) _ _ hmono hmono
    (red k (r + t) κ)
  obtain ⟨v, w, u, S, hN, hv, hu, hw₀⟩ := perm_normal r t w₀
  have hq' : (p' : GL (Fin (r + t)) 𝓀[k]) * GlobalTheory.Parabolic.permGL 𝓀[k] v ∈ parab 𝓀[k] (part r t) :=
    mul_mem (blockTri_mem_parab p'.2) (permGL_mem_parab _ hv)
  have hq : GlobalTheory.Parabolic.permGL 𝓀[k] u * (p : GL (Fin (r + t)) 𝓀[k]) ∈ parab 𝓀[k] (part r t) :=
    mul_mem (permGL_mem_parab _ hu) (blockTri_mem_parab p.2)
  obtain ⟨Q', hQ'red, hQ'0⟩ := exists_lift (k := k)
    ((p' : GL (Fin (r + t)) 𝓀[k]) * GlobalTheory.Parabolic.permGL 𝓀[k] v)
  obtain ⟨Q, hQred, -⟩ := exists_lift (k := k)
    (GlobalTheory.Parabolic.permGL 𝓀[k] u * (p : GL (Fin (r + t)) 𝓀[k]))
  have hredκ : red k (r + t) κ =
      red k (r + t) Q' * red k (r + t) (permO k (r + t) w) * red k (r + t) Q := by
    rw [hQ'red, hQred, red_permO, hbr, hw₀, map_mul, map_mul]
    simp only [mul_assoc]
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = (Q' * permO k (r + t) w * Q)⁻¹ * κ := ⟨_, rfl⟩
  have hκ₁red : red k (r + t) κ₁ = 1 := by
    rw [hκ₁]
    simp only [map_mul, map_inv]
    rw [← hredκ, inv_mul_cancel]
  obtain ⟨y, hy⟩ : ∃ y, y = Q * κ₁ := ⟨_, rfl⟩
  have hyP : red k (r + t) y ∈ parab 𝓀[k] (part r t) := by
    rw [hy, map_mul, hκ₁red, mul_one, hQred]
    exact hq
  obtain ⟨a, d, had⟩ := exists_blocks y hyP
  have hInclQ' : incl k (r + t) Q' ∈ parab k (part r t) := by
    rw [mem_parab_iff_lower_left_eq_zero]
    intro i j
    rw [incl_val, hQ'0 _ _ (mem_parab_iff_lower_left_eq_zero.mp hq' i j)]
    simp
  have hdiag : diagO a 1 * diagO a⁻¹ 1 = (1 : GL (Fin (r + t)) 𝒪[k]) := by
    unfold diagO
    rw [← map_mul, Prod.mk_mul_mk, mul_inv_cancel, mul_one, Prod.mk_one_one, map_one]
  obtain ⟨h, hh⟩ : ∃ h, h = diagO a⁻¹ 1 * y := ⟨_, rfl⟩
  have hhb : HasBlocks h 1 d := by
    rw [hh]
    exact hasBlocks_split had
  refine ⟨⟨b * incl k (r + t) Q', mul_mem hbP hInclQ'⟩, w, S, a, 1, h, d, hN, map_one _, hhb, ?_⟩
  have hcancel : diagO a 1 * (diagO a⁻¹ 1 * y) = y := by rw [← mul_assoc, hdiag, one_mul]
  have hκeq : κ = Q' * permO k (r + t) w * (diagO a 1 * h) := by
    rw [hh, hcancel, hy, hκ₁]
    group
  rw [hg, ← hκ', hκeq, map_mul, map_mul, map_mul, incl_permO, incl_diagO_one]
  simp only [Subgroup.coe_mk, mul_assoc]
end GlobalTheory.TypeDim.Coset
