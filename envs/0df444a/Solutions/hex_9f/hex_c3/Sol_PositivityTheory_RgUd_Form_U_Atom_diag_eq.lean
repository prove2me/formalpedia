-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.diag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:50.854628+00:00
-- url     : https://prove2.me/submissions/ef78f1a4-8b0f-4da1-82b1-a8227cf3a72f

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_df.hex_f1.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_ker
import Theorems.hex_14.hex_79.Thm_PositivityTheory_RgUd_Form_U_Atom_decomp
import Theorems.hex_00.hex_00.Thm_PositivityTheory_RgUd_Form_U_Atom_annulus_null
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_7b.hex_42.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_congr_char
import Theorems.hex_55.hex_c6.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_zero_char
import Theorems.hex_04.hex_8b.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_small_ann
import Theorems.hex_3a.hex_1a.Thm_PositivityTheory_RgUd_Form_U_Atom_isCompact_sup
import Theorems.hex_c5.hex_95.Thm_PositivityTheory_RgUd_Form_U_Atom_isOpen_stabSub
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
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir Filter Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hψ : Continuous ψ) (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hψ hπ hpsd hB
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution {A₀ : AddSubgroup (Fin (m + 1) → k)} {B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hψ1 : ψ ≠ 1) (hA₀ : IsLat A₀)
    (hd : IsDens ψ h π A₀ B B') (hB'0 : ∀ v, B' v v = 0) (v : V) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) :
    B (avg (1 : AddChar k Circle) h π 0 A v) v = B v v := by
  classical
  have hS : (stabSub h π v : Set (Fin (m + 1) → k)) ∈ 𝓝 (0 : Fin (m + 1) → k) :=
    (isOpen_stabSub h π hπ v).mem_nhds (zero_mem _)
  obtain ⟨Ξ₀, hΞ₀c, hΞ₀⟩ := exists_small_ann ψ hψ hψ1 (m + 1) _ hS
  have hΞ : IsLat (Ξ₀ ⊔ A) := ⟨isCompact_sup _ _ hΞ₀c hA.1, AddSubgroup.isOpen_mono le_sup_right hA.2⟩
  have hv : ∀ t, (∀ ξ ∈ Ξ₀ ⊔ A, ψ (ξ ⬝ᵥ t) = 1) → π (colEl k m N h t) v = v :=
    fun t ht => hΞ₀ t fun ξ hξ => ht ξ (le_sup_left (b := A) hξ)
  obtain ⟨R, c, hR, hRtr, hdec⟩ := decomp hψ hπ hpsd hB _ hΞ v hv hA
  obtain ⟨ξ₀, ⟨hξ₀R, hξ₀H⟩, huniq⟩ := hRtr 0 (zero_mem _)
  have hξ₀A : ξ₀ ∈ annSub k ψ A := by
    have := (AddSubgroup.mem_inf.1 hξ₀H).2
    rw [zero_sub] at this
    simpa using (annSub k ψ A).neg_mem this
  have hn : ∑ ξ ∈ R.erase ξ₀, avg ψ h π ξ A v ∈ LinearMap.ker B := by
    refine Submodule.sum_mem _ fun ξ hξ => ?_
    obtain ⟨hξne, hξR⟩ := Finset.mem_erase.1 hξ
    refine annulus_null hψ hπ hpsd hB hA₀ hd hB'0 _ hΞ v hv hA ξ (hR ξ hξR) fun hξA => hξne ?_
    refine huniq ξ ⟨hξR, ?_⟩
    rw [zero_sub]
    exact AddSubgroup.mem_inf.2 ⟨neg_mem (hR ξ hξR), neg_mem hξA⟩
  have hP : avg ψ h π ξ₀ A v = avg (1 : AddChar k Circle) h π 0 A v := by
    rw [avg_congr_char h π ψ hψ hπ hA (ξ' := 0) (fun a ha => by rw [hξ₀A a ha, zero_dotProduct, AddChar.map_zero_eq_one]) v,
      avg_zero_char h π ψ 0 rfl]
  obtain ⟨n, hnB, hv'⟩ : ∃ n ∈ LinearMap.ker B, v = c • (avg (1 : AddChar k Circle) h π 0 A v + n) := by
    refine ⟨_, hn, ?_⟩
    conv_lhs => rw [hdec]
    rw [← Finset.add_sum_erase R _ hξ₀R, hP]
  have h1 : avg (1 : AddChar k Circle) h π 0 A v =
      c • (avg (1 : AddChar k Circle) h π 0 A v + avg (1 : AddChar k Circle) h π 0 A n) := by
    have := congrArg (avg (1 : AddChar k Circle) h π 0 A) hv'
    rwa [P_smul hπ hA, P_add hπ hA, P_idem hπ hA] at this
  have h2 : v - avg (1 : AddChar k Circle) h π 0 A v = c • (n - avg (1 : AddChar k Circle) h π 0 A n) := by
    calc v - avg (1 : AddChar k Circle) h π 0 A v
        = c • (avg (1 : AddChar k Circle) h π 0 A v + n) -
            c • (avg (1 : AddChar k Circle) h π 0 A v + avg (1 : AddChar k Circle) h π 0 A n) := by
          rw [← hv', ← h1]
      _ = c • (n - avg (1 : AddChar k Circle) h π 0 A n) := by
          rw [← smul_sub]
          congr 1
          abel
  have hPn : avg (1 : AddChar k Circle) h π 0 A n ∈ LinearMap.ker B := by
    rw [← avg_zero_char h π ψ 0 rfl]
    exact avg_ker hψ hπ hpsd hB 0 hA hnB
  have hmem : v - avg (1 : AddChar k Circle) h π 0 A v ∈ LinearMap.ker B := by
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hnB hPn)
  rw [LinearMap.mem_ker] at hmem
  have := congrArg (fun f => f v) hmem
  simp only [map_sub, LinearMap.sub_apply, LinearMap.zero_apply] at this
  exact (sub_eq_zero.1 this).symm
end PositivityTheory.RgUd.Form.U.Atom
