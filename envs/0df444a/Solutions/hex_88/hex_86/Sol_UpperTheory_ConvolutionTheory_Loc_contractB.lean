-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.contractB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:56:35.198929+00:00
-- url     : https://prove2.me/submissions/4a22247c-b8c7-4369-bc2b-1f50c688ff46

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_32.hex_31.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractB
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
private theorem fixB {ι : Type} [Fintype ι] (r c : ValueGroupWithZero E) (hc : c < 1) (F : (ι → E) → (ι → E))
    (hS : ∀ u, (∀ j, valuation E (u j) ≤ r) → ∀ j, valuation E (F u j) ≤ r)
    (hF : ∀ u u', (∀ j, valuation E (u j) ≤ r) → (∀ j, valuation E (u' j) ≤ r) → ∀ ρ,
      (∀ j, valuation E (u j - u' j) ≤ ρ) → ∀ j, valuation E (F u j - F u' j) ≤ c * ρ) :
    ∃ u, (∀ j, valuation E (u j) ≤ r) ∧ F u = u := by
  haveI : MulArchimedean (ValueGroupWithZero E) := isRankLeOne_iff_mulArchimedean.1 inferInstance
  have hK : IsCompact (Set.pi Set.univ fun _ : ι => {x : E | valuation E x ≤ r}) :=
    isCompact_univ_pi fun _ => IsNonarchimedeanLocalField.isCompact_closedBall E r
  have hin : ∀ m : ℕ, ∀ j, valuation E (F^[m] 0 j) ≤ r := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have hd : ∀ m : ℕ, ∀ j, valuation E (F^[m + 1] 0 j - F^[m] 0 j) ≤ c ^ m * r := by
    intro m
    induction m with
    | zero => intro j; simpa using hin 1 j
    | succ m ih =>
      intro j
      have := hF _ _ (hin (m + 1)) (hin m) _ ih j
      rw [← Function.iterate_succ_apply' F (m + 1), ← Function.iterate_succ_apply' F m] at this
      rwa [pow_succ', mul_assoc]
  obtain ⟨p, hp, hcl⟩ := hK.exists_mapClusterPt_of_frequently (l := Filter.atTop) (f := fun m : ℕ => F^[m] 0)
    (Filter.Frequently.of_forall fun m j _ => hin m j)
  have hp' : ∀ j, valuation E (p j) ≤ r := fun j => hp j trivial
  refine ⟨p, hp', funext fun j => ?_⟩
  by_contra hne
  have hd0 : valuation E (F p j - p j) ≠ 0 := by simpa [sub_eq_zero] using hne
  set d := valuation E (F p j - p j) with hdd
  have hN : {u : ι → E | ∀ l, valuation E (u l - p l) < d} ∈ nhds p := by
    rw [Set.setOf_forall]
    refine Filter.iInter_mem.2 fun l => ?_
    exact (continuous_apply l).continuousAt.preimage_mem_nhds
      ((IsValuativeTopology.hasBasis_nhds (p l)).mem_of_mem (i := Units.mk0 d hd0) trivial)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, c ^ m * r < d := by
    by_cases hr : r = 0
    · exact Filter.Eventually.of_forall fun m => by simpa [hr] using zero_lt_iff.2 hd0
    · obtain ⟨m₀, hm₀⟩ := exists_pow_lt₀ hc (Units.mk0 (d / r) (div_ne_zero hd0 hr))
      refine Filter.eventually_atTop.2 ⟨m₀, fun m hm => ?_⟩
      have h1 : c ^ m < d / r := (pow_le_pow_right_of_le_one' hc.le hm).trans_lt hm₀
      exact (lt_div_iff₀ (zero_lt_iff.2 hr)).1 h1
  obtain ⟨m, hm1, hm2⟩ := ((mapClusterPt_iff_frequently.1 hcl _ hN).and_eventually hev).exists
  have h1 := hF _ _ (hin m) hp' d (fun l => (hm1 l).le) j
  rw [← Function.iterate_succ_apply' F m] at h1
  have h2 : valuation E (F^[m + 1] 0 j - F p j) < d :=
    h1.trans_lt (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hd0))
  have h3 := (hd m j).trans_lt hm2
  have e : F p j - p j = ((F^[m + 1] 0 j - F^[m] 0 j) + (F^[m] 0 j - p j)) - (F^[m + 1] 0 j - F p j) := by ring
  have : valuation E (F p j - p j) < d := by
    rw [e]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ h3 (hm1 j)) h2
  exact lt_irrefl _ this
omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in

private theorem boundB {n : ℕ} {r : ValueGroupWithZero E} (hr : r < 1) (M : Matrix (Fin n) (Fin n) E)
    (hM : ∀ i j, valuation E (M i j - (1 : Matrix (Fin n) (Fin n) E) i j) ≤ r) (y : Fin n → E)
    (ρ : ValueGroupWithZero E) (h : ∀ i, valuation E ((M *ᵥ y) i) ≤ ρ) (i : Fin n) : valuation E (y i) ≤ ρ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun l => valuation E (y l)) ⟨i, Finset.mem_univ i⟩
  refine (hi₀ i (Finset.mem_univ i)).trans ?_
  by_contra hlt
  push Not at hlt
  have h0 : 0 < valuation E (y i₀) := zero_le.trans_lt hlt
  have e : y i₀ = (M *ᵥ y) i₀ - ∑ l, (M i₀ l - (1 : Matrix (Fin n) (Fin n) E) i₀ l) * y l := by
    simp [sub_mul, Finset.sum_sub_distrib, mulVec, dotProduct, one_apply]
  have h2 : valuation E (∑ l, (M i₀ l - (1 : Matrix (Fin n) (Fin n) E) i₀ l) * y l) ≤ r * valuation E (y i₀) :=
    Valuation.map_sum_le _ fun l _ => by
      rw [map_mul]; exact mul_le_mul' (hM _ _) (hi₀ l (Finset.mem_univ l))
  have : valuation E (y i₀) < valuation E (y i₀) := by
    conv_lhs => rw [e]
    exact Valuation.map_sub_lt _ ((h i₀).trans_lt hlt)
      (h2.trans_lt (by simpa using mul_lt_mul_of_pos_right hr h0))
  exact lt_irrefl _ this
private theorem ball_invB {n : ℕ} {r : ValueGroupWithZero E} (hr : r < 1) {a : GL (Fin n) E} (ha : a ∈ ball n r) :
    a⁻¹ ∈ ball n r := by
  intro i j
  refine boundB hr (a : Matrix (Fin n) (Fin n) E) ha
    (fun l => ((a⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) l j - (1 : Matrix (Fin n) (Fin n) E) l j) r
    (fun l => ?_) i
  have e : (a : Matrix (Fin n) (Fin n) E) * (((a⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) - 1) = 1 - a := by
    rw [mul_sub, ← Units.val_mul, mul_inv_cancel, mul_one, Units.val_one]
  have e2 := congrFun (congrFun e l) j
  have := ha l j
  rw [← Valuation.map_neg, neg_sub, ← Matrix.sub_apply, ← e2] at this
  exact this
private theorem ball_mulB {n : ℕ} {r : ValueGroupWithZero E} (hr : r < 1) {a b : GL (Fin n) E} (ha : a ∈ ball n r)
    (hb : b ∈ ball n r) : a * b ∈ ball n r := by
  intro i j
  have e : ((a * b : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) - 1 =
      ((a : Matrix (Fin n) (Fin n) E) - 1) * ((b : Matrix (Fin n) (Fin n) E) - 1) +
        ((a : Matrix (Fin n) (Fin n) E) - 1) + ((b : Matrix (Fin n) (Fin n) E) - 1) := by
    rw [Units.val_mul]; noncomm_ring
  rw [← Matrix.sub_apply, e, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sum_le _ fun l _ => ?_) (ha i j)) (hb i j)
  rw [map_mul]
  exact (mul_le_mul' (ha i l) ((hb l j).trans hr.le)).trans (mul_one r).le
private theorem ball_sgB {n : ℕ} {r : ValueGroupWithZero E} {σ : E ≃+* E} (hσ : Isom σ) {a : GL (Fin n) E}
    (ha : a ∈ ball n r) : sg σ a ∈ ball n r := by
  intro i j
  have := ha i j
  rw [← hσ, map_sub] at this
  have e : σ ((1 : Matrix (Fin n) (Fin n) E) i j) = (1 : Matrix (Fin n) (Fin n) E) i j := by
    simp [one_apply, apply_ite σ]
  rw [e] at this
  exact this
private theorem gridInteriorVertexDecompTransport {n : ℕ} {σ : E ≃+* E} (hσ : Isom σ) {r c : ValueGroupWithZero E} (hc : c < 1) (hr : r ≤ c)
    (m : Matrix (Fin n) (Fin n) E) (hm : ∀ i j, valuation E (m i j) ≤ r) (e α β : Fin n → E)
    (he : ∀ j, valuation E (e j) ≤ 1) (i : Fin n) (P : Fin n → Prop) [DecidablePred P]
    (hα : ∀ j, ¬ P j → valuation E (α j) ≤ c) (hβ : ∀ j, P j → valuation E (β j) ≤ c)
    (hβ1 : ∀ j, valuation E (β j) ≤ 1) :
    ∃ u w : Fin n → E, (∀ j, valuation E (u j) ≤ r) ∧ (∀ j, valuation E (w j) ≤ r) ∧
      (∀ j, w j = ∑ l, (e l + β l * u l) * m l j) ∧
      (∀ j, P j → σ (u j) = β j * u j + w j - w i * σ (u j)) ∧
      (∀ j, ¬ P j → u j = σ (α j * u j) + w i * σ (α j * u j) - w j) := by
  have hσ' : ∀ x, valuation E (σ.symm x) = valuation E x := fun x => by rw [← hσ, RingEquiv.apply_symm_apply]
  have hr1 : r ≤ 1 := hr.trans hc.le
  let w : (Fin n → E) → Fin n → E := fun u j => ∑ l, (e l + β l * u l) * m l j
  have hw : ∀ u, (∀ j, valuation E (u j) ≤ r) → ∀ j, valuation E (w u j) ≤ r := fun u hu j =>
    Valuation.map_sum_le _ fun l _ => by
      rw [map_mul]
      refine (mul_le_mul' (Valuation.map_add_le _ (he l) ?_) (hm l j)).trans (one_mul r).le
      rw [map_mul]
      exact mul_le_one' (hβ1 l) ((hu l).trans hr1)
  have hw' : ∀ u u' : Fin n → E, ∀ ρ, (∀ j, valuation E (u j - u' j) ≤ ρ) →
      ∀ j, valuation E (w u j - w u' j) ≤ c * ρ := fun u u' ρ h j => by
    rw [← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [show (e l + β l * u l) * m l j - (e l + β l * u' l) * m l j = β l * (m l j * (u l - u' l)) by ring,
      map_mul, map_mul]
    exact (mul_le_mul' (hβ1 l) (mul_le_mul' ((hm l j).trans hr) (h l))).trans (one_mul _).le
  have key : ∀ (x x' y y' : E) (ρ : ValueGroupWithZero E), valuation E x ≤ c → valuation E y' ≤ 1 →
      valuation E (x - x') ≤ c * ρ → valuation E (y - y') ≤ ρ → valuation E (x * σ y - x' * σ y') ≤ c * ρ := by
    intro x x' y y' ρ h1 h2 h3 h4
    rw [show x * σ y - x' * σ y' = x * σ (y - y') + (x - x') * σ y' by rw [map_sub]; ring]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, hσ]; exact mul_le_mul' h1 h4
    · rw [map_mul, hσ]; exact (mul_le_mul' h3 h2).trans (mul_one _).le
  obtain ⟨u, hu, hfix⟩ := fixB r c hc
    (fun u j => if P j then σ.symm (β j * u j + w u j - w u i * σ (u j))
      else σ (α j * u j) + w u i * σ (α j * u j) - w u j)
    (by
      intro u hu j
      split_ifs with h
      · rw [hσ']
        refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (hw u hu j)) ?_
        · rw [map_mul]; exact (mul_le_mul' (hβ1 j) (hu j)).trans (one_mul _).le
        · rw [map_mul, hσ]; exact (mul_le_mul' ((hw u hu i).trans hr1) (hu j)).trans (one_mul _).le
      · have h1 : valuation E (σ (α j * u j)) ≤ r := by
          rw [hσ, map_mul]; exact (mul_le_mul' ((hα j h).trans hc.le) (hu j)).trans (one_mul _).le
        refine Valuation.map_sub_le _ (Valuation.map_add_le _ h1 ?_) (hw u hu j)
        rw [map_mul]; exact (mul_le_mul' ((hw u hu i).trans hr1) h1).trans (one_mul _).le)
    (by
      intro u u' hu hu' ρ hρ j
      split_ifs with h
      · rw [← map_sub, hσ', show β j * u j + w u j - w u i * σ (u j) - (β j * u' j + w u' j - w u' i * σ (u' j)) =
          β j * (u j - u' j) + (w u j - w u' j) - (w u i * σ (u j) - w u' i * σ (u' j)) by ring]
        refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (hw' u u' ρ hρ j)) ?_
        · rw [map_mul]; exact mul_le_mul' (hβ j h) (hρ j)
        · exact key _ _ _ _ _ ((hw u hu i).trans hr) ((hu' j).trans hr1) (hw' u u' ρ hρ i) (hρ j)
      · rw [show σ (α j * u j) + w u i * σ (α j * u j) - w u j - (σ (α j * u' j) + w u' i * σ (α j * u' j) - w u' j) =
          σ (α j * (u j - u' j)) + (w u i * σ (α j * u j) - w u' i * σ (α j * u' j)) - (w u j - w u' j) by
            rw [mul_sub, map_sub]; ring]
        have ha1 : valuation E (α j) ≤ 1 := (hα j h).trans hc.le
        refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) (hw' u u' ρ hρ j)
        · rw [hσ, map_mul]; exact mul_le_mul' (hα j h) (hρ j)
        · refine key _ _ _ _ _ ((hw u hu i).trans hr) ?_ (hw' u u' ρ hρ i) ?_
          · rw [map_mul]; exact mul_le_one' ha1 ((hu' j).trans hr1)
          · rw [← mul_sub, map_mul]; exact (mul_le_mul' ha1 (hρ j)).trans (one_mul _).le)
  refine ⟨u, w u, hu, hw u hu, fun _ => rfl, fun j h => ?_, fun j h => ?_⟩
  · have := congrFun hfix j
    simp only [if_pos h] at this
    exact (σ.symm_apply_eq.1 this).symm
  · have := congrFun hfix j
    simp only [if_neg h] at this
    exact this.symm
private theorem rowB {n : ℕ} {σ : E ≃+* E} (hσ : Isom σ) {t : Fin n → Eˣ} (ht : Strict t)
    {r : ValueGroupWithZero E} (hr : r < 1) (b : Matrix (Fin n) (Fin n) E)
    (hb : ∀ i j, valuation E (b i j - (1 : Matrix (Fin n) (Fin n) E) i j) ≤ r) (i : Fin n) :
    ∃ (x : Fin n → E) (s : E), (∀ j, valuation E (x j - (1 : Matrix (Fin n) (Fin n) E) i j) ≤ r) ∧
      valuation E (s - 1) ≤ r ∧ ∀ j, ∑ l, x l * (t l : E) * b l j = (t i : E) * s * σ (x j) := by
  let α : Fin n → E := fun j => if j < i then 1 else if j = i then 0 else (t i : E) / t j
  let β : Fin n → E := fun j => if j < i then (t j : E) / t i else if j = i then 0 else 1
  have hq : ∀ p q, p < q → valuation E ((t p : E) / t q) ≤ uniformizer E := fun p q h => by
    rw [le_uniformizer_iff, map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simp))]
    exact ht p q h
  have hα : ∀ j, ¬ j < i → valuation E (α j) ≤ uniformizer E := fun j h => by
    simp only [α, if_neg h]
    split_ifs with h'
    · simp
    · exact hq _ _ (by omega)
  have hβ : ∀ j, j < i → valuation E (β j) ≤ uniformizer E := fun j h => by
    simp only [β, if_pos h]
    exact hq _ _ h
  have hα1 : ∀ j, valuation E (α j) ≤ 1 := fun j => by
    by_cases h : j < i
    · simp [α, h]
    · exact (hα j h).trans uniformizer_lt_one.le
  have hβ1 : ∀ j, valuation E (β j) ≤ 1 := fun j => by
    by_cases h : j < i
    · exact (hβ j h).trans uniformizer_lt_one.le
    · simp only [β, if_neg h]
      split_ifs <;> simp
  have hαβ : ∀ j, α j * t j = t i * β j := fun j => by
    simp only [α, β]
    split_ifs <;> field_simp
    simp
  obtain ⟨u, w, hu, hw, hw', h1, h2⟩ := gridInteriorVertexDecompTransport hσ uniformizer_lt_one (le_uniformizer_iff.2 hr) (b - 1) hb
    (fun j => (1 : Matrix (Fin n) (Fin n) E) i j) α β
    (fun j => by rw [one_apply]; split_ifs <;> simp) i (· < i) hα hβ hβ1
  refine ⟨fun j => (1 : Matrix (Fin n) (Fin n) E) i j + α j * u j, 1 + w i, fun j => ?_, by simpa using hw i,
    fun j => ?_⟩
  · rw [add_sub_cancel_left, map_mul]
    exact (mul_le_mul' (hα1 j) (hu j)).trans (one_mul _).le
  · have e1 : ∀ l, ((1 : Matrix (Fin n) (Fin n) E) i l + α l * u l) * (t l : E) =
        t i * ((1 : Matrix (Fin n) (Fin n) E) i l + β l * u l) := fun l => by
      have : (1 : Matrix (Fin n) (Fin n) E) i l * (t l : E) = t i * (1 : Matrix (Fin n) (Fin n) E) i l := by
        by_cases h : i = l
        · subst h; simp
        · simp [one_apply_ne h]
      linear_combination this + u l * hαβ l
    have e2 : ∑ l, ((1 : Matrix (Fin n) (Fin n) E) i l + β l * u l) * b l j =
        (1 : Matrix (Fin n) (Fin n) E) i j + β j * u j + w j := by
      rw [hw' j]
      simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, one_apply (i := _) (j := j), mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    simp only [e1, mul_assoc]
    rw [← Finset.mul_sum, e2]
    congr 1
    rcases lt_trichotomy j i with h | h | h
    · have := h1 j h
      have ea : α j = 1 := by simp [α, h]
      rw [one_apply_ne h.ne', ea, one_mul, zero_add, zero_add]
      linear_combination -this
    · subst h
      simp [α, β]
    · have := h2 j h.not_gt
      have eb : β j = 1 := by simp [β, h.not_gt, h.ne']
      rw [one_apply_ne h.ne, eb, one_mul, zero_add, zero_add]
      linear_combination this
end UpperTheory.ConvolutionTheory.Loc
end

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E), Isom σ → ∀ t : Fin n → Eˣ, Strict t → ∀ r : ValueGroupWithZero E, r < 1 →
      ∀ a ∈ ball n r, ∀ b ∈ ball n r, ∃ k ∈ ball n r, ∃ s : Fin n → Eˣ, (∀ i, valuation E ((s i : E) - 1) ≤ r) ∧
        a * diagT E (Fin n) t * b = k⁻¹ * diagT E (Fin n) (t * s) * sg σ k := by
  intro E _ _ _ _ n σ hσ t ht r hr a ha b hb
  have hb' : b * sg σ a ∈ ball n r := ball_mulB hr hb (ball_sgB hσ ha)
  choose x s hx hs h using rowB hσ ht hr _ hb'
  have hdet : (Matrix.of x).det ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hy (funext fun i => ?_)
    simpa using boundB hr (Matrix.of x) hx y 0 (fun l => by simp [hy0]) i
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => by
    have := (hs i).trans_lt hr
    simp [h0] at this
  let k : GL (Fin n) E := GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hk : k ∈ ball n r := hx
  have e : k * diagT E (Fin n) t * (b * sg σ a) =
      diagT E (Fin n) (t * fun i => Units.mk0 (s i) (hs0 i)) * sg σ k := by
    ext i j
    rw [Units.val_mul, Units.val_mul, Units.val_mul _ (sg σ k), val_diagT, val_diagT, diagonal_mul, Matrix.mul_apply]
    simp only [mul_diagonal]
    exact h i j
  refine ⟨k * a⁻¹, ball_mulB hr hk (ball_invB hr ha), fun i => Units.mk0 (s i) (hs0 i), hs, ?_⟩
  rw [map_mul (sg σ), map_inv (sg σ), mul_assoc (k * a⁻¹)⁻¹, ← mul_assoc _ (sg σ k), ← e]
  group
end UpperTheory.ConvolutionTheory.Loc
