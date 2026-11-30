-- Prove2me | solution 1 for GlobalTheory.LocGL.exists_eq_mulShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:28.183186+00:00
-- url     : https://prove2.me/submissions/76ffd7af-2925-4053-9b2c-bfc14151e746

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d8.hex_35.Thm_GlobalTheory_SplitWeil_Model_exists_isUnitVol
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_6b.hex_45.Thm_GlobalTheory_SplitWeil_add_mem_cball
import Theorems.hex_5e.hex_d8.Thm_GlobalTheory_SplitWeil_exists_cball_addChar_eq_one
import Theorems.hex_e3.hex_bb.Thm_GlobalTheory_SplitWeil_exists_hasConductor_of_continuous
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_SplitWeil_exists_isUnitVol
import Theorems.hex_c5.hex_a5.Thm_GlobalTheory_SplitWeil_fourier_eq_zero
import Theorems.hex_e0.hex_6d.Thm_GlobalTheory_SplitWeil_fourier_inversion
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_SplitWeil_isCompact_cball
import Theorems.hex_39.hex_63.Thm_GlobalTheory_SplitWeil_isOpen_cball
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
import Theorems.hex_63.hex_84.Thm_GlobalTheory_SplitWeil_neg_mem_cball
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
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


section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
namespace GlobalTheory.LocGL
section Chars
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem cball_subset_cball_of_valuation_le {s t : kˣ} (h : valuation k (t : k) ≤ valuation k (s : k)) :
    cball t ⊆ cball s := fun x (hx : valuation k x ≤ valuation k (t : k)) => le_trans hx h
private theorem exists_shift_of_conductor_of_trivial_on_cball {ψ ψ' : AddChar k Circle} {c t s : kˣ} (h : HasConductor ψ c)
    (ht : ∀ z ∈ cball t, ψ' z = 1) (hts : cball t ⊆ cball s) :
    ∃ y ∈ cball (c * t⁻¹), ∀ x ∈ cball s, ψ (x * y) = ψ' x := by
  let _ : MeasurableSpace k := borel k
  have _ : BorelSpace k := ⟨rfl⟩
  obtain ⟨ν, hν, hν1⟩ := exists_isUnitVol k
  have _ := hν
  have h0s : (0 : k) ∈ cball s := by simp [cball]
  set f : k → ℂ := (cball s).indicator fun x => (ψ' x : ℂ) with hf
  have hfinv : ∀ z ∈ cball t, ∀ x, f (x + z) = f x := by
    intro z hz x
    have hzs : z ∈ cball s := hts hz
    by_cases hx : x ∈ cball s
    · have hxz : x + z ∈ cball s := add_mem_cball hx hzs
      simp only [hf, Set.indicator_of_mem hx, Set.indicator_of_mem hxz, AddChar.map_add_eq_mul,
        ht z hz, mul_one]
    · have hxz : x + z ∉ cball s := fun hxz => hx (by simpa using add_mem_cball hxz (neg_mem_cball hzs))
      simp only [hf, Set.indicator_of_notMem hx, Set.indicator_of_notMem hxz]
  have hSB : f ∈ SB k := by
    refine ⟨?_, ?_⟩
    · rw [IsLocallyConstant.iff_exists_open]
      intro x
      refine ⟨(· - x) ⁻¹' cball t, (isOpen_cball t).preimage (continuous_id.sub continuous_const),
        ?_, fun x' hx' => ?_⟩
      · simp [cball]
      · have e := hfinv (x' - x) hx' x
        rwa [add_sub_cancel] at e
    · refine HasCompactSupport.intro (isCompact_cball s) fun x hx => ?_
      simp only [hf, Set.indicator_of_notMem hx]
  have hf0 : f 0 = 1 := by
    simp only [hf, Set.indicator_of_mem h0s, AddChar.map_zero_eq_one, Circle.coe_one]
  obtain ⟨y, hy⟩ : ∃ y, ∫ x, f x * (ψ (x * y) : ℂ) ∂ν ≠ 0 := by
    by_contra hne
    have hall : ∀ y, ∫ x, f x * (ψ (x * y) : ℂ) ∂ν = 0 := fun y => not_not.1 fun h => hne ⟨y, h⟩
    have hI : ∫ y, (∫ x, f x * (ψ (x * y) : ℂ) ∂ν) ∂ν = 0 := by simp [hall]
    rw [fourier_inversion ν h hSB, hf0, mul_one] at hI
    have hvol : ν.real (𝒪[k] : Set k) = 1 := by simp [Measure.real, hν1]
    have hpos : (0 : ℝ) < ν.real (𝒪[k] : Set k) ^ 2 * nabs k c := by
      rw [hvol, one_pow, one_mul]
      exact nabs_pos k c
    exact hpos.ne' (Complex.ofReal_eq_zero.1 hI)
  have hyc : y ∈ cball (c * t⁻¹) := by
    by_contra hyc
    exact hy (fourier_eq_zero ν h hfinv hyc)
  have key : ∀ x0 ∈ cball s, (ψ' x0 : ℂ) * (ψ (x0 * y) : ℂ) = 1 := by
    intro x0 hx0
    let g : k → ℂ := fun x => f x * (ψ (x * y) : ℂ)
    have hshift : ∀ x, g (x0 + x) = ((ψ' x0 : ℂ) * (ψ (x0 * y) : ℂ)) * g x := by
      intro x
      by_cases hx : x ∈ cball s
      · have hxx : x0 + x ∈ cball s := add_mem_cball hx0 hx
        simp only [g, hf, Set.indicator_of_mem hx, Set.indicator_of_mem hxx, add_mul,
          AddChar.map_add_eq_mul, Circle.coe_mul]
        ring
      · have hxx : x0 + x ∉ cball s := fun hxx =>
          hx (by simpa using add_mem_cball (neg_mem_cball hx0) hxx)
        simp only [g, hf, Set.indicator_of_notMem hx, Set.indicator_of_notMem hxx, zero_mul, mul_zero]
    have hI : ∫ x, g x ∂ν = ((ψ' x0 : ℂ) * (ψ (x0 * y) : ℂ)) * ∫ x, g x ∂ν := by
      calc ∫ x, g x ∂ν = ∫ x, g (x0 + x) ∂ν := (integral_add_left_eq_self g x0).symm
        _ = ∫ x, ((ψ' x0 : ℂ) * (ψ (x0 * y) : ℂ)) * g x ∂ν := by simp_rw [hshift]
        _ = _ := integral_const_mul _ _
    exact mul_right_cancel₀ hy (hI.symm.trans (one_mul _).symm)
  refine ⟨-y, neg_mem_cball hyc, fun x hx => ?_⟩
  have e : ψ' x * ψ (x * y) = 1 := Circle.ext (by rw [Circle.coe_mul, Circle.coe_one]; exact key x hx)
  rw [mul_neg, AddChar.map_neg_eq_inv]
  exact (eq_inv_of_mul_eq_one_left e).symm
end Chars
section Generic
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
variable [TopologicalSpace k]
variable [ValuativeRel k] [IsNonarchimedeanLocalField k]
end Generic
end GlobalTheory.LocGL
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocGL
theorem _root_.solution {ψ ψ' : AddChar k Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h' : Continuous ψ') :
    ∃ a : k, ψ' = ψ.mulShift a := by
  have _ : T2Space k := t2Space k
  obtain ⟨c, hc⟩ := exists_hasConductor_of_continuous ψ hψ h1
  obtain ⟨t, ht⟩ := exists_cball_addChar_eq_one ψ' h'

  let Y : kˣ → Set k := fun s => cball (c * t⁻¹) ∩ {y | ∀ x ∈ cball s, ψ (x * y) = ψ' x}
  have hYc : ∀ s, IsClosed (Y s) := by
    intro s
    refine (isCompact_cball _).isClosed.inter ?_
    have e : {y | ∀ x ∈ cball s, ψ (x * y) = ψ' x} = ⋂ x ∈ cball s, {y | ψ (x * y) = ψ' x} := by
      ext y
      simp
    rw [e]
    exact isClosed_biInter fun x _ =>
      isClosed_eq (f := fun y => ψ (x * y)) (hψ.comp (continuous_const_mul x)) continuous_const
  have hYk : ∀ s, IsCompact (Y s) := fun s =>
    (isCompact_cball _).of_isClosed_subset (hYc s) Set.inter_subset_left
  have hYn : ∀ s, (Y s).Nonempty := by
    intro s
    rcases le_total (valuation k (t : k)) (valuation k (s : k)) with hle | hle
    · obtain ⟨y, hy, hy'⟩ := exists_shift_of_conductor_of_trivial_on_cball hc ht (cball_subset_cball_of_valuation_le hle)
      exact ⟨y, hy, hy'⟩
    · obtain ⟨y, hy, hy'⟩ := exists_shift_of_conductor_of_trivial_on_cball (s := t) hc ht subset_rfl
      exact ⟨y, hy, fun x hx => hy' x (cball_subset_cball_of_valuation_le hle hx)⟩
  have hYd : Directed (· ⊇ ·) Y := by
    intro s₁ s₂
    rcases le_total (valuation k (s₁ : k)) (valuation k (s₂ : k)) with hle | hle
    · exact ⟨s₂, fun y hy => ⟨hy.1, fun x hx => hy.2 x (cball_subset_cball_of_valuation_le hle hx)⟩, subset_rfl⟩
    · exact ⟨s₁, subset_rfl, fun y hy => ⟨hy.1, fun x hx => hy.2 x (cball_subset_cball_of_valuation_le hle hx)⟩⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Y hYd hYn hYk hYc
  rw [Set.mem_iInter] at hy
  refine ⟨y, ?_⟩
  ext x
  rw [AddChar.mulShift_apply, mul_comm]
  by_cases hx : x = 0
  · simp [hx]
  · have hxx : x ∈ cball (Units.mk0 x hx) := by simp [cball]
    rw [(hy (Units.mk0 x hx)).2 x hxx]
end GlobalTheory.LocGL
