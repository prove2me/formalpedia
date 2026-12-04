-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.factClsFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:04:19.263154+00:00
-- url     : https://prove2.me/submissions/5e1c77b6-d0fc-4f6d-a834-2f0edaa09876

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Theorems.hex_17.hex_ed.Thm_Formalism_MainNotions_Gaps_LG_Par_clsFinite_of
import Theorems.hex_8d.hex_f5.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_int_of_std
import Theorems.hex_f1.hex_36.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_dual_of_std
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_64.hex_f4.Thm_Formalism_UG_P_standard_hermitian_form_definite
import Theorems.hex_6e.hex_87.Thm_P2M_Formalism_BasicNotions_Examples__cmData_ca341a69d2fc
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution : FactClsFinite := by
  intro R H T pz piG h
  have hσ : ∀ τ : H.E →+* ℂ, τ.comp (Examples₂.conjF H : H.E →+* H.E) = (starRingEnd ℂ).comp τ := by
    intro τ
    ext x
    exact Examples₂.emb_conj H τ x
  have hstd := standard_hermitian_form_definite H.F H.E (Fin R.k) (Examples₂.conjF H) hσ
    (fun e he => ⟨⟨e, (Examples₂.conj_eq_self_iff H e).1 he⟩, rfl⟩) (Examples₂.cmData H).totReal
  refine Par.clsFinite_of (hostPar H T pz piG) hσ hstd.1 (by simp [hostPar]) hstd.2.1 h.T_prime.ne_zero
    (fun i => (H.g_prime i).ne_zero) ?_ (Par.cls_int_of_std _ rfl) (Par.cls_dual_of_std _ rfl h.pz_norm)
  refine ⟨⟨H.conj (pz : H.E), map_isIntegral_int (H.conj : H.E →+* H.E) (RingOfIntegers.isIntegral_coe pz)⟩, ?_⟩
  apply RingOfIntegers.ext
  show H.conj (pz : H.E) * (pz : H.E) = ((T : 𝓞 H.E) : H.E)
  rw [mul_comm, h.pz_norm]
  simp
end Formalism.MainNotions.Gaps.LG
