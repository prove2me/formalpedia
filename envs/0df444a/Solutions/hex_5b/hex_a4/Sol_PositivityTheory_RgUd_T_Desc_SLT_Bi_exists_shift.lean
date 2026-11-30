-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.exists_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:50:01.030658+00:00
-- url     : https://prove2.me/submissions/06f3eaa4-1f4d-4fc1-b80b-f716a875c595

import Definitions.hex_b0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_OpenSlice
import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Theorems.hex_dc.hex_02.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_smulA_apply
import Theorems.hex_34.hex_7d.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_conjA_apply
import Theorems.hex_10.hex_e0.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_valuation_pi_ne_zero
import Theorems.hex_5e.hex_52.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_exists_scale
import Theorems.hex_04.hex_51.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_val_mul_le
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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


attribute [local simp] PositivityTheory.RgUd.T.Desc.SLT.Bi.smulA_apply
attribute [local simp] PositivityTheory.RgUd.T.Desc.SLT.Bi.conjA_apply
section
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem exists_mat_scale (A : Matrix (Fin n) (Fin n) k) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ i j, valuation k (pi k) ^ a * valuation k (A i j) ≤ 1 := by
  choose N hN using fun p : Fin n × Fin n => exists_scale (A p.1 p.2)
  refine ⟨Finset.univ.sup N + 1, by omega, fun i j => ?_⟩
  have hle : N (i, j) ≤ Finset.univ.sup N + 1 :=
    (Finset.le_sup (f := N) (Finset.mem_univ (i, j))).trans (Nat.le_succ _)
  calc valuation k (pi k) ^ (Finset.univ.sup N + 1) * valuation k (A i j)
      ≤ valuation k (pi k) ^ N (i, j) * valuation k (A i j) :=
        mul_le_mul' (pow_le_pow_right_of_le_one' (GLnLocal.valuation_uniformizer_lt_one k).le hle) le_rfl
    _ ≤ 1 := hN (i, j)
private theorem le_inv_of_scale {a : ℕ} {y : ValueGroupWithZero k}
    (h : valuation k (pi k) ^ a * y ≤ 1) : y ≤ (valuation k (pi k) ^ a)⁻¹ := by
  have hp : valuation k (pi k) ^ a ≠ 0 := pow_ne_zero _ valuation_pi_ne_zero
  calc y = (valuation k (pi k) ^ a)⁻¹ * (valuation k (pi k) ^ a * y) := by
        rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    _ ≤ (valuation k (pi k) ^ a)⁻¹ * 1 := mul_le_mul' le_rfl h
    _ = _ := mul_one _
private theorem conj_mem_Bz {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {u : GL (Fin n) k} (hu : u ∈ Gz Z)
    {x : Matrix (Fin n) (Fin n) k} (hx : x ∈ Bz Z) : conjA u x ∈ Bz Z := by
  intro a ha
  have h1 := hu a ha
  have h2 : a * u⁻¹.val = u⁻¹.val * a := (GzS Z).inv_mem (x := u) hu a ha
  have h3 := hx a ha
  simp only [conjA_apply]
  calc a * (u.val * x * u⁻¹.val) = (a * u.val) * x * u⁻¹.val := by simp only [mul_assoc]
    _ = u.val * (a * x) * u⁻¹.val := by rw [h1]; simp only [mul_assoc]
    _ = u.val * x * (a * u⁻¹.val) := by rw [h3]; simp only [mul_assoc]
    _ = u.val * x * u⁻¹.val * a := by rw [h2]; simp only [mul_assoc]
private theorem conj_val_le (u : GL (Fin n) k) {a b t : ℕ}
    (hu : ∀ i j, valuation k (pi k) ^ a * valuation k (u i j) ≤ 1)
    (hu' : ∀ i j, valuation k (pi k) ^ b * valuation k ((u⁻¹ : GL (Fin n) k) i j) ≤ 1)
    {x : Matrix (Fin n) (Fin n) k} (hx : ∀ i j, valuation k (x i j) ≤ valuation k (pi k) ^ (t + (a + b)))
    (i l : Fin n) : valuation k ((conjA u x) i l) ≤ valuation k (pi k) ^ t := by
  have hpa : valuation k (pi k) ^ a ≠ 0 := pow_ne_zero _ valuation_pi_ne_zero
  have hpb : valuation k (pi k) ^ b ≠ 0 := pow_ne_zero _ valuation_pi_ne_zero
  have h1 := val_mul_le (A := u.val) (fun i j => le_inv_of_scale (hu i j)) hx
  have h2 := val_mul_le h1 (fun i j => le_inv_of_scale (hu' i j)) i l
  refine h2.trans (le_of_eq ?_)
  rw [pow_add, pow_add]
  calc (valuation k (pi k) ^ a)⁻¹ * (valuation k (pi k) ^ t * (valuation k (pi k) ^ a * valuation k (pi k) ^ b)) *
        (valuation k (pi k) ^ b)⁻¹
      = valuation k (pi k) ^ t * ((valuation k (pi k) ^ a)⁻¹ * valuation k (pi k) ^ a) *
        (valuation k (pi k) ^ b * (valuation k (pi k) ^ b)⁻¹) := by ac_rfl
    _ = valuation k (pi k) ^ t := by rw [inv_mul_cancel₀ hpa, mul_inv_cancel₀ hpb, mul_one, mul_one]
end PositivityTheory.RgUd.T.Desc.SLT.Bi
end
end

set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (g : GL (Fin n) k) (hg : g ∈ Gz Z) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ j : ℕ, ∀ x ∈ Lat Z (j + c), conjA g x ∈ Lat Z j ∧ conjA g⁻¹ x ∈ Lat Z j := by
  obtain ⟨a, ha1, ha⟩ := exists_mat_scale (g.val)
  obtain ⟨b, -, hb⟩ := exists_mat_scale ((g⁻¹ : GL (Fin n) k).val)
  have hg' : g⁻¹ ∈ Gz Z := (GzS Z).inv_mem (x := g) hg
  refine ⟨a + b, by omega, fun t x hx => ⟨⟨conj_mem_Bz hg hx.1, ?_⟩, ⟨conj_mem_Bz hg' hx.1, ?_⟩⟩⟩
  · exact conj_val_le g ha hb hx.2
  · refine conj_val_le (a := b) (b := a) g⁻¹ hb (by simpa using ha) (fun i l => ?_)
    rw [add_comm b a]; exact hx.2 i l
end PositivityTheory.RgUd.T.Desc.SLT.Bi
