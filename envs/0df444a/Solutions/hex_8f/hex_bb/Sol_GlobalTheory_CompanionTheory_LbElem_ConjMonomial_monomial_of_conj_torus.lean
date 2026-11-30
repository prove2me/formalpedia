-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbElem.ConjMonomial.monomial_of_conj_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:58:22.10148+00:00
-- url     : https://prove2.me/submissions/623cb28e-b2a4-4a40-8ec5-815f56e52523

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Theorems.hex_9a.hex_b8.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_tor_offDiag
import Theorems.hex_9d.hex_76.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_mem_tor_of_offDiag
import Theorems.hex_62.hex_6e.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_eq_diagonal_of_offDiag
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.ConjMonomial
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LbElem.ConjMonomial
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], ∀ (N : ℕ) (y D D' : GL (Fin N) k), D ∈ PositivityTheory.Lbc.Tor k N →
    D' ∈ PositivityTheory.Lbc.Tor k N →
    (∀ i j : Fin N, i ≠ j →
      (D' : Matrix (Fin N) (Fin N) k) i i ≠ (D' : Matrix (Fin N) (Fin N) k) j j) →
    y⁻¹ * D * y = D' →
    ∃ (σ : Equiv.Perm (Fin N)) (w : GL (Fin N) k), (w : Matrix (Fin N) (Fin N) k) = σ.permMatrix k ∧
      ∃ s ∈ PositivityTheory.Lbc.Tor k N, y = w * s := by
  intro k _ _ _ _ N y D D' hD hD' hdist hconj
  have hcomm : D * y = y * D' := by
    rw [← hconj]
    group
  have hmat : (D : Matrix (Fin N) (Fin N) k) * (y : Matrix (Fin N) (Fin N) k) =
      (y : Matrix (Fin N) (Fin N) k) * (D' : Matrix (Fin N) (Fin N) k) := by
    simpa using congrArg (fun g : GL (Fin N) k => (g : Matrix (Fin N) (Fin N) k)) hcomm
  have hent : ∀ i j, (D : Matrix (Fin N) (Fin N) k) i i * (y : Matrix (Fin N) (Fin N) k) i j =
      (y : Matrix (Fin N) (Fin N) k) i j * (D' : Matrix (Fin N) (Fin N) k) j j := by
    intro i j
    have h1 := congrFun (congrFun hmat i) j
    rw [eq_diagonal_of_offDiag (D : Matrix (Fin N) (Fin N) k) (fun a b hab => tor_offDiag hD hab),
      eq_diagonal_of_offDiag (D' : Matrix (Fin N) (Fin N) k) (fun a b hab => tor_offDiag hD' hab),
      Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    simpa using h1

  have hsupp : ∀ i j, (y : Matrix (Fin N) (Fin N) k) i j ≠ 0 →
      (D : Matrix (Fin N) (Fin N) k) i i = (D' : Matrix (Fin N) (Fin N) k) j j := by
    intro i j hij
    have h1 := hent i j
    rw [mul_comm] at h1
    exact mul_left_cancel₀ hij h1

  have hcol : ∀ j, ∃ i, (y : Matrix (Fin N) (Fin N) k) i j ≠ 0 := by
    intro j
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun g : GL (Fin N) k => (g : Matrix (Fin N) (Fin N) k) j j) (inv_mul_cancel y)
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_zero (fun l _ => by rw [hc l, mul_zero])] at h1
    exact zero_ne_one h1
  choose f hf using hcol
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    apply hdist a b hne
    rw [← hsupp _ _ (hf a), ← hsupp _ _ (hf b), hab]
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 hinj
  let τ : Equiv.Perm (Fin N) := Equiv.ofBijective f hbij
  have hτ : ∀ j, τ j = f j := fun j => rfl

  have hzero : ∀ i j, i ≠ f j → (y : Matrix (Fin N) (Fin N) k) i j = 0 := by
    intro i j hij
    by_contra hne
    obtain ⟨b, rfl⟩ := hbij.2 i
    have hbj : b ≠ j := fun e => hij (by rw [e])
    apply hdist b j hbj
    rw [← hsupp _ _ (hf b), ← hsupp _ _ hne]
  have hdet : (τ⁻¹.permMatrix k).det ≠ 0 := by
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ⁻¹) with h | h <;> simp [h]
  let w : GL (Fin N) k := Matrix.GeneralLinearGroup.mkOfDetNeZero (τ⁻¹.permMatrix k) hdet
  have hw : (w : Matrix (Fin N) (Fin N) k) = τ⁻¹.permMatrix k := rfl
  refine ⟨τ⁻¹, w, hw, w⁻¹ * y, ?_, by group⟩
  apply mem_tor_of_offDiag
  intro a b hab
  have hprod : (w : Matrix (Fin N) (Fin N) k) * ((w⁻¹ * y : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) =
      (y : Matrix (Fin N) (Fin N) k) := by
    rw [← Units.val_mul, mul_inv_cancel_left]
  rw [hw, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul] at hprod
  have h1 := congrFun (congrFun hprod (τ a)) b
  simp only [Matrix.submatrix_apply, id] at h1
  have h2 : τ⁻¹ (τ a) = a := by simp
  rw [h2] at h1
  rw [h1]
  apply hzero
  rw [← hτ]
  exact fun e => hab (τ.injective e)
end GlobalTheory.CompanionTheory.LbElem.ConjMonomial
