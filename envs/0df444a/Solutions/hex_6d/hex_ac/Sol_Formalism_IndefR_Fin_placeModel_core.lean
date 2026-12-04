-- Prove2me | solution 1 for Formalism.IndefR.Fin.placeModel_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:36:06.685602+00:00
-- url     : https://prove2.me/submissions/8f5612c9-bbd5-4169-932c-b09f131cbf80

import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum
import Definitions.hex_c0.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FourUniq
import Definitions.hex_58.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_HeisSt
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Theorems.hex_6f.hex_ea.Thm_Formalism_IndefR_Fin_half_div
import Theorems.hex_b4.hex_76.Thm_Formalism_IndefR_Fin_heisO_comm_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ba.hex_ae.Thm_Formalism_IndefR_Eqv_thetaO_add
import Theorems.hex_57.hex_06.Thm_Formalism_IndefR_Eqv_thetaO_smul
import Theorems.hex_25.hex_3b.Thm_Formalism_IndefR_Fin_Four_IsInv_add
import Theorems.hex_83.hex_d4.Thm_Formalism_IndefR_Fin_Four_IsSB_add
import Theorems.hex_e1.hex_cb.Thm_Formalism_IndefR_Fin_Four_IsSB_modul
import Theorems.hex_ea.hex_11.Thm_Formalism_IndefR_Fin_Four_IsSB_smul
import Theorems.hex_c5.hex_79.Thm_Formalism_IndefR_Fin_Four_IsSB_trans
import Theorems.hex_62.hex_d3.Thm_Formalism_IndefR_Fin_Four_model_mem_span
import Theorems.hex_90.hex_24.Thm_Formalism_IndefR_Fin_Four_model_unique
import Theorems.hex_0e.hex_b0.Thm_Formalism_IndefR_Fin_exists_placeModel
import Theorems.hex_57.hex_bf.Thm_Formalism_IndefR_Fin_finite_qt_of
import Theorems.hex_55.hex_a4.Thm_Formalism_IndefR_Fin_heisL_apply
import Theorems.hex_d2.hex_b8.Thm_Formalism_IndefR_Fin_heisStable
import Theorems.hex_98.hex_8a.Thm_Formalism_IndefR_Fin_isSBHalf_iff
import Theorems.hex_58.hex_cc.Thm_Formalism_IndefR_Fin_nsmul_eq_zero_WO
import Theorems.hex_ea.hex_8d.Thm_Formalism_IndefR_Fin_psi_ne_zero
import Theorems.hex_cb.hex_ae.Thm_Formalism_IndefR_Fin_symplO_add_left
import Theorems.hex_4e.hex_00.Thm_Formalism_IndefR_Fin_symplO_add_right
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)
open Classical
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (e₁ : AE D) (he : e₁ * cA D e₁ = 0) (Λ : AddSubgroup (WO S T))
    (f₀ : WO S T → ℂ) (hf₀ : IsThetaFunO ψ S T f₀)
    (hLL : ∀ x ∈ Λ, IsHalf e₁ x → ∀ y ∈ Λ, IsHalf (cA D e₁) y → ψ (symplO S T x y) = 1)
    (hdY : ∀ y, IsHalf (cA D e₁) y → (∀ x ∈ Λ, IsHalf e₁ x → ψ (symplO S T x y) = 1) → y ∈ Λ)
    (hdX : ∀ x, IsHalf e₁ x → (∀ y ∈ Λ, IsHalf (cA D e₁) y → ψ (symplO S T x y) = 1) → x ∈ Λ)
    (hfX : ∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ Λ, IsHalf e₁ u →
      ∃ r ∈ R, ∃ v ∈ Λ, IsHalf e₁ v ∧ u = r + k • v)
    (hfY : ∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ Λ, IsHalf (cA D e₁) u →
      ∃ r ∈ R, ∃ v ∈ Λ, IsHalf (cA D e₁) v ∧ u = r + k • v)
    (hoX : ∀ x, IsHalf e₁ x → ∃ k : ℕ, 0 < k ∧ k • x ∈ Λ)
    (hoY : ∀ y, IsHalf (cA D e₁) y → ∃ k : ℕ, 0 < k ∧ k • y ∈ Λ)
    (hvX : ∀ u ∈ Λ, IsHalf e₁ u → heisO ψ S T u f₀ = f₀)
    (hvY : ∀ u ∈ Λ, IsHalf (cA D e₁) u → heisO ψ S T u f₀ = f₀) :
    ∃ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) e₁ Λ 1 f₀ Tm ∧
      (∀ Tm', IsPlaceModel ψ (symplO S T) (heisO ψ S T) e₁ Λ 1 f₀ Tm' → ∀ Φ, IsSBHalf e₁ Λ Φ → Tm' Φ = Tm Φ) ∧
      (∀ Φ, IsSBHalf e₁ Λ Φ → IsThetaFunO ψ S T (Tm Φ)) ∧
      ∀ Φ, IsSBHalf e₁ Λ Φ → ∀ u : WO S T, (∀ a, IsHalf e₁ a → symplO S T u a = 0) →
        (∀ y, IsHalf (cA D e₁) y → symplO S T u y = 0) → heisO ψ S T u f₀ = f₀ → heisO ψ S T u (Tm Φ) = Tm Φ := by
  have mi := fun {x : WO S T} {H K : AddSubgroup (WO S T)} (h : x ∈ H ⊓ K) => AddSubgroup.mem_inf.1 h
  obtain ⟨Tm, hTm, -⟩ := exists_placeModel ψ S T e₁ he Λ f₀ hLL hdY hfX hfY hoX hoY hvX hvY

  have hχl : ∀ t t' y : WO S T, ψ (symplO S T (t + t') y) = ψ (symplO S T t y) * ψ (symplO S T t' y) := fun t t' y => by
    simp only [symplO_add_left, AddChar.map_add_eq_mul]
  have hχr : ∀ t y y' : WO S T, ψ (symplO S T t (y + y')) = ψ (symplO S T t y) * ψ (symplO S T t y') := fun t y y' => by
    simp only [symplO_add_right, AddChar.map_add_eq_mul]
  have hχ0 : ∀ t y : WO S T, ψ (symplO S T t y) ≠ 0 := fun t y => psi_ne_zero ψ _
  have hLL' : ∀ x ∈ Λ ⊓ halfSub S T e₁, ∀ y ∈ Λ ⊓ halfSub S T (cA D e₁), ψ (symplO S T x y) = 1 :=
    fun x hx y hy => hLL x (mi hx).1 (mi hx).2 y (mi hy).1 (mi hy).2
  have hdX' : ∀ x ∈ halfSub S T e₁, (∀ y ∈ Λ ⊓ halfSub S T (cA D e₁), ψ (symplO S T x y) = 1) → x ∈ Λ :=
    fun x hx h => hdX x hx fun y hy hye => h y (AddSubgroup.mem_inf.2 ⟨hy, hye⟩)
  have hdivX : ∀ k : ℕ, 0 < k → ∀ s ∈ halfSub S T e₁, ∃ t ∈ halfSub S T e₁, k • t = s := fun k hk s hs => by
    obtain ⟨t, ht, hts⟩ := half_div S T hk hs
    exact ⟨t, ht, hts⟩
  have hdivY : ∀ k : ℕ, 0 < k → ∀ s ∈ halfSub S T (cA D e₁), ∃ t ∈ halfSub S T (cA D e₁), k • t = s :=
    fun k hk s hs => by
      obtain ⟨t, ht, hts⟩ := half_div S T hk hs
      exact ⟨t, ht, hts⟩
  have hfinX : ∀ k, 0 < k → Finite (Four.Qt k (Λ ⊓ halfSub S T e₁)) := fun k hk => by
    obtain ⟨R, hR⟩ := hfX k hk
    exact finite_qt_of S T R fun u hu => by
      obtain ⟨r, hr, v, hv, hve, huv⟩ := hR u (mi hu).1 (mi hu).2
      exact ⟨r, hr, v, AddSubgroup.mem_inf.2 ⟨hv, hve⟩, huv⟩
  have hfinY : ∀ k, 0 < k → Finite (Four.Qt k (Λ ⊓ halfSub S T (cA D e₁))) := fun k hk => by
    obtain ⟨R, hR⟩ := hfY k hk
    exact finite_qt_of S T R fun u hu => by
      obtain ⟨r, hr, v, hv, hve, huv⟩ := hR u (mi hu).1 (mi hu).2
      exact ⟨r, hr, v, AddSubgroup.mem_inf.2 ⟨hv, hve⟩, huv⟩
  have htf : ∀ k : ℕ, 0 < k → ∀ t : WO S T, k • t = 0 → t = 0 := fun k hk t h => nsmul_eq_zero_WO S T hk h

  have abs : ∀ Tm', IsPlaceModel ψ (symplO S T) (heisO ψ S T) e₁ Λ 1 f₀ Tm' →
      (∀ Φ, Four.IsSB Λ (halfSub S T e₁) Φ → ∀ x ∈ halfSub S T e₁,
        Tm' (fun t => Φ (t + x)) = heisL ψ S T x (Tm' Φ)) ∧
      (∀ Φ, Four.IsSB Λ (halfSub S T e₁) Φ → ∀ y ∈ halfSub S T (cA D e₁),
        Tm' (fun t => ψ (symplO S T t y) * Φ t) = heisL ψ S T y (Tm' Φ)) ∧
      Tm' (fun t => if t ∈ Λ ∧ t ∈ halfSub S T e₁ then (1 : ℂ) else 0) = f₀ := by
    intro Tm' h'
    refine ⟨fun Φ hΦ x hx => h'.trans Φ ((isSBHalf_iff S T).2 hΦ) x hx,
      fun Φ hΦ y hy => h'.modul Φ ((isSBHalf_iff S T).2 hΦ) y hy, ?_⟩
    have := h'.vac
    rw [one_smul] at this
    exact this
  obtain ⟨htr, hmo, hva⟩ := abs Tm hTm
  have hspan : ∀ Φ, IsSBHalf e₁ Λ Φ → Tm Φ ∈ Submodule.span ℂ
      {v | ∃ a ∈ halfSub S T e₁, ∃ y ∈ halfSub S T (cA D e₁), v = heisL ψ S T a (heisL ψ S T y f₀)} :=
    fun Φ hΦ => Four.model_mem_span hχl hχr hχ0 hLL' hdX' hdivX hdivY hfinX hfinY htf Tm htr hmo hva
      ((isSBHalf_iff S T).1 hΦ)
  refine ⟨Tm, hTm, fun Tm' h' Φ hΦ => ?_, fun Φ hΦ => ?_, fun Φ hΦ u hua huy hu0 => ?_⟩
  · obtain ⟨htr', hmo', hva'⟩ := abs Tm' h'
    exact Four.model_unique hχl hχr hχ0 hLL' hdX' hdivX hdivY hfinX hfinY htf Tm Tm' htr hmo hva htr' hmo' hva'
      ((isSBHalf_iff S T).1 hΦ)
  · have hzero : IsThetaFunO ψ S T 0 := by
      have := Formalism.IndefR.Eqv.thetaO_smul (0 : ℂ) hf₀
      rwa [zero_smul] at this
    have hmem := hspan Φ hΦ
    generalize Tm Φ = v₀ at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, -, y, -, rfl⟩ := hv
      exact heisStable ψ hψ S T a _ (heisStable ψ hψ S T y f₀ hf₀)
    | zero => exact hzero
    | add v w _ _ hv hw => exact Formalism.IndefR.Eqv.thetaO_add hv hw
    | smul c v _ hv => exact Formalism.IndefR.Eqv.thetaO_smul c hv
  · have hmem := hspan Φ hΦ
    generalize Tm Φ = v₀ at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha, y, hy, rfl⟩ := hv
      simp only [heisL_apply]
      rw [heisO_comm_of ψ S T (hua a ha), heisO_comm_of ψ S T (huy y hy), hu0]
    | zero =>
      funext w
      simp [heisO]
    | add v w _ _ hv hw =>
      have := (heisL ψ S T u).map_add v w
      rw [heisL_apply, heisL_apply, heisL_apply] at this
      rw [this, hv, hw]
    | smul c v _ hv =>
      have := (heisL ψ S T u).map_smul c v
      rw [heisL_apply, heisL_apply] at this
      rw [this, hv]
end Formalism.IndefR.Fin
