-- Prove2me | solution 1 for GlobalTheory.TypeDim.Coset.perm_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:53:29.601984+00:00
-- url     : https://prove2.me/submissions/17eb83cb-5e6d-4649-897b-5308eebfceee

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
import Definitions.hex_28.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriMemParab
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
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



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.Coset
namespace GlobalTheory.TypeDim.Coset
theorem _root_.solution (r t : ℕ) (w₀ : Equiv.Perm (Fin (r + t))) :
    ∃ (v w u : Equiv.Perm (Fin (r + t))) (S : Finset (Fin r)),
      Nice r t w S ∧ Pres r t v ∧ Pres r t u ∧ w₀ = v * w * u := by
  classical

  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin r),
      A = Finset.univ.filter (fun s => ¬ ((w₀ (Fin.castAdd t s) : ℕ) < r)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin t),
      C = Finset.univ.filter (fun x => (w₀ (Fin.natAdd r x) : ℕ) < r) := ⟨_, rfl⟩
  have hmemA : ∀ s, s ∈ A ↔ ¬ ((w₀ (Fin.castAdd t s) : ℕ) < r) := fun s => by simp [hA]
  have hmemC : ∀ x, x ∈ C ↔ (w₀ (Fin.natAdd r x) : ℕ) < r := fun x => by simp [hC]
  have hsum : ∑ p : Fin (r + t), (if ((w₀ p : Fin (r + t)) : ℕ) < r then 1 else 0) = r := by
    refine (Equiv.sum_comp w₀ (fun q : Fin (r + t) => if (q : ℕ) < r then 1 else 0)).trans ?_
    rw [Fin.sum_univ_add]
    simp
  rw [Fin.sum_univ_add] at hsum
  simp only [Finset.sum_boole, Nat.cast_id] at hsum
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r))) (fun s => (w₀ (Fin.castAdd t s) : ℕ) < r)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have hcard : A.card = C.card := by
    rw [hA, hC]
    omega
  obtain ⟨e⟩ : Nonempty (A ≃ C) := Fintype.card_eq.mp (by simpa using hcard)

  let φ : Fin r ⊕ Fin t → Fin r ⊕ Fin t :=
    Sum.elim (fun s => if h : s ∈ A then Sum.inr (e ⟨s, h⟩).1 else Sum.inl s)
      (fun x => if h : x ∈ C then Sum.inl (e.symm ⟨x, h⟩).1 else Sum.inr x)
  have hφ : Function.Involutive φ := by
    rintro (s | x)
    · by_cases h : s ∈ A
      · simp [φ, h, (e ⟨s, h⟩).2]
      · simp [φ, h]
    · by_cases h : x ∈ C
      · simp [φ, h, (e.symm ⟨x, h⟩).2]
      · simp [φ, h]
  let w : Equiv.Perm (Fin (r + t)) := finSumFinEquiv.permCongr (Function.Involutive.toPerm φ hφ)
  have hw : ∀ z, w (finSumFinEquiv z) = finSumFinEquiv (φ z) := fun z => by
    simp [w, Equiv.permCongr_apply]
  have hww : ∀ x, w (w x) = x := fun x => by
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    rw [hw, hw, hφ]
  have hwA : ∀ s, s ∈ A → ∃ x ∈ C, w (Fin.castAdd t s) = Fin.natAdd r x := fun s h =>
    ⟨_, (e ⟨s, h⟩).2, by rw [← finSumFinEquiv_apply_left, hw]; simp [φ, h]⟩
  have hwA' : ∀ s, s ∉ A → w (Fin.castAdd t s) = Fin.castAdd t s := fun s h => by
    rw [← finSumFinEquiv_apply_left, hw]; simp [φ, h]
  refine ⟨w₀ * w, w, 1, A, ?_, ?_, ?_, ?_⟩
  · unfold GlobalTheory.TypeDim.Nice
    refine ⟨fun i hi => hwA' i hi, fun i hi => ?_, fun h0 => ?_⟩
    · obtain ⟨x, -, hx⟩ := hwA i hi
      have hsymm : w.symm (Fin.castAdd t i) = w (Fin.castAdd t i) :=
        (Equiv.symm_apply_eq w).mpr (hww _).symm
      rw [hsymm, hx]
      simp
    · have hC0 : C = ∅ := Finset.card_eq_zero.mp (by rw [← hcard, h0, Finset.card_empty])
      refine Equiv.ext fun x => ?_
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
      rw [hw]
      rcases z with s | y <;> simp [φ, h0, hC0]
  · intro i j hij
    have hlt : ((w₀ (w (Fin.castAdd t j)) : Fin (r + t)) : ℕ) < r := by
      by_cases hj : j ∈ A
      · obtain ⟨x, hx, hxw⟩ := hwA j hj
        rw [hxw]
        exact (hmemC x).mp hx
      · rw [hwA' j hj]
        simpa [hmemA] using hj
    rw [Equiv.Perm.mul_apply] at hij
    rw [← hij] at hlt
    simp at hlt
  · intro i j hij
    have h1 := congrArg Fin.val hij
    have h2 := j.2
    simp only [Equiv.Perm.one_apply, Fin.coe_natAdd, Fin.coe_castAdd] at h1
    omega
  · have hww' : w * w = 1 := Equiv.ext fun x => hww x
    rw [mul_one, mul_assoc, hww', mul_one]
end GlobalTheory.TypeDim.Coset
